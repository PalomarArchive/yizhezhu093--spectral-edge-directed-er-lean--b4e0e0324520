module

public import PruneWords

/-! ## A matched neighborhood restricts to any induced subgraph -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Prune
open TreeSpace Neighborhood Finset TreeGreen

variable {n m k : ℕ} {e : Fin m ↪ Fin n} {τ : Ω} {ℓ : Word → Fin n}
  {ω : Bernoulli.Ω n} {i : Fin m} {η : ℝ}

def induced (ω : Bernoulli.Ω n) (e : Fin m ↪ Fin n) : Bernoulli.Ω m :=
  fun p => ω (e p.1,e p.2)

private theorem parent_snoc (f : Word → Fin n) (v : Word) (a : Letter) (b : Bool) (x : Fin n) :
    Parent f (v ++ [a]) b x ↔ b = false ∧ f v = x := by
  simp [Parent,snoc_eq]

private theorem parents (f : Word → Fin m) (K : Kept)
    (he : ∀ v ∈ ball (reduced K) (k+1), e (f v) = ℓ (encode K v))
    {w : Word} (hw : w ∈ ball (reduced K) k) (b : Bool) (x : Fin m) :
    Parent ℓ (encode K w) b (e x) ↔ Parent f w b x := by
  refine List.reverseRecOn (motive := fun u => u ∈ ball (reduced K) k →
    (Parent ℓ (encode K u) b (e x) ↔ Parent f u b x)) w (by simp [Parent]) ?_ hw
  rintro v ⟨c,j⟩ _ hv
  have hv' := ball_mono _ (Nat.le_succ _) (parent_mem hv)
  rw [encode_snoc,parent_snoc,parent_snoc,← he v hv',e.injective.eq_iff]

private theorem children (f : Word → Fin m)
    (he : ∀ v ∈ ball (reduced (retain e τ ℓ)) (k+1),
      e (f v) = ℓ (encode (retain e τ ℓ) v))
    {w : Word} (hw : w ∈ ball (reduced (retain e τ ℓ)) k) (b : Bool) (x : Fin m) :
    (∃ j < τ (encode (retain e τ ℓ) w,b), ℓ (encode (retain e τ ℓ) w ++ [(b,j)]) = e x) ↔
      ∃ j < reduced (retain e τ ℓ) (w,b), f (w ++ [(b,j)]) = x := by
  let K := retain e τ ℓ
  constructor
  · rintro ⟨j,hj,hx⟩
    have hm : j ∈ K (encode K w) b := retained.mpr ⟨hj,⟨x,hx.symm⟩⟩
    obtain ⟨a,ha,heq⟩ := number_surj hm
    refine ⟨a,ha,e.injective ?_⟩
    have hh := he (w ++ [(b,a)]) (mem_snoc.mpr ⟨hw,ha⟩)
    rw [hh,encode_snoc,heq]
    exact hx
  · rintro ⟨j,hj,hx⟩
    refine ⟨number (K (encode K w) b) j, (retained.mp (number_mem hj)).1, ?_⟩
    have hh := he (w ++ [(b,j)]) (mem_snoc.mpr ⟨hw,hj⟩)
    rw [encode_snoc,hx] at hh
    exact hh.symm

theorem restrict (h : Match k (e i) ω τ ℓ) :
    ∃ f, Match k i (induced ω e) (reduced (retain e τ ℓ)) f := by
  let K := retain e τ ℓ
  letI : Nonempty (Fin m) := ⟨i⟩
  let f := fun v => Function.invFun e (ℓ (encode K v))
  have he (v) (hv : v ∈ ball (reduced K) (k+1)) : e (f v) = ℓ (encode K v) :=
    Function.invFun_eq (encode_range ⟨i,h.root.symm⟩ hv)
  refine ⟨f,e.injective ((he [] (nil_mem _ _)).trans h.root),?_,?_⟩
  · intro v hv w hw hf
    apply encode_inj K _ hv hw
    apply h.inj (encode_mem _ _ _ hv) (encode_mem _ _ _ hw)
    rw [← he v hv, ← he w hw,hf]
  intro v hv b x
  have ha : induced ω e (arc v b (f v) x) =
      ω (arc (encode K v) b (ℓ (encode K v)) (e x)) := by
    rw [← he v (ball_mono _ (Nat.le_succ _) hv)]
    unfold induced arc
    rw [active_encode]
    split <;> rfl
  rw [ha, h.neighbors _ (encode_mem _ _ _ hv) b (e x),
    parents f K he hv, children f he hv]

theorem degree_le (e : Fin m ↪ Fin n) (τ : Ω) (ℓ : Word → Fin n) (k : ℕ) :
    degree k (reduced (retain e τ ℓ)) ≤ degree k τ := by
  let K := retain e τ ℓ
  obtain ⟨v,hv,hmax⟩ := exists_mem_eq_sup (ball (reduced K) k) ⟨[],nil_mem _ _⟩
    (fun w => max (reduced K (w,false)) (reduced K (w,true)))
  have hb (b : Bool) : (reduced K (v,b):ℝ) ≤ degree k τ := by
    apply le_trans _ (le_degree (encode_mem e τ ℓ hv) b)
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans_eq (card_range _)
  rw [degree,hmax,Nat.cast_max]
  exact max_le (hb _) (hb _)

theorem err_le (he : 0 < η) (e : Fin m ↪ Fin n) (τ : Ω) (ℓ : Word → Fin n) (k : ℕ) :
    err η k (reduced (retain e τ ℓ)) ≤ err η k τ := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ he.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (degree_le _ _ _ _) (mul_nonneg (by norm_num)
    (charge_nonneg he _))

end SpectralEdge.Prune
end
