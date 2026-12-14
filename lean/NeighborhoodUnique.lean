module

public import Neighborhood

/-! # Uniqueness of ordered neighborhoods and their cylinders -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace MeasureTheory

variable {n m k : ℕ} {τ σ : Ω} {i : Fin n}
variable {ω : Bernoulli.Ω n} {ℓ f : Word → Fin n}

theorem ball_eq (h : σ ∈ cylinder m τ) (hk : k ≤ m+1) :
    ball τ k = ball σ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext w
    refine List.reverseRecOn (motive := fun w => w ∈ ball τ (k+1) ↔ w ∈ ball σ (k+1))
      w (by simp) ?_
    rintro u ⟨b,j⟩ _
    rw [mem_snoc, mem_snoc, ← ih (by omega)]
    exact and_congr_right fun hu => by rw [h u (ball_mono τ (by omega : k ≤ m) hu) b]

theorem refl (m : ℕ) (τ : Ω) : τ ∈ cylinder m τ := fun _ _ _ => rfl

theorem cylinder_eq (h : σ ∈ cylinder m τ) : cylinder m τ = cylinder m σ := by
  ext υ
  simp only [cylinder, Set.mem_setOf_eq, ← ball_eq h (Nat.le_succ m)]
  exact forall_congr' fun w => forall_congr' fun hw =>
    forall_congr' fun b => by rw [h w hw b]

theorem match_eq (h : σ ∈ cylinder m τ) :
    Match m i ω τ ℓ ↔ Match m i ω σ ℓ := by
  constructor
  · intro e
    refine ⟨e.root, by rw [← ball_eq h le_rfl]; exact e.inj, ?_⟩
    rw [← ball_eq h (Nat.le_succ m)]
    intro w hw b x
    rw [h w hw b]
    exact e.neighbors w hw b x
  · intro e
    refine ⟨e.root, by rw [ball_eq h le_rfl]; exact e.inj, ?_⟩
    intro w hw b x
    rw [← h w hw b]
    exact e.neighbors w (ball_eq h (Nat.le_succ m) ▸ hw) b x

theorem finiteEvent_eq (i : Fin n) (h : σ ∈ cylinder m τ) :
    finiteEvent m i τ = finiteEvent m i σ := by
  ext ω
  simp only [finiteEvent, Set.mem_setOf_eq]
  refine exists_congr fun ℓ => and_congr (match_eq h) ?_
  unfold Sorted
  rw [← ball_eq h (Nat.le_succ m)]
  exact forall_congr' fun w => forall_congr' fun hw =>
    forall_congr' fun b => by rw [h w hw b]

def coords (m : ℕ) (τ : Ω) := ball τ m ×ˢ (Finset.univ : Finset Bool)

theorem cylinder_inter (m : ℕ) (τ : Ω) :
    cylinder m τ = ⋂ j ∈ coords m τ, (fun σ : Ω => σ j) ⁻¹' {τ j} := by
  ext σ
  simp [coords, cylinder, forall_and]

theorem cylinder_meas (m : ℕ) (τ : Ω) : MeasurableSet (cylinder m τ) := by
  rw [cylinder_inter]
  exact MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ =>
    (measurable_pi_apply j) (measurableSet_singleton _))

private theorem count_eq {l : ℕ} {a : ℕ → Fin n} {b : ℕ → Fin n}
    (ha : StrictMono (fun j : Fin k => a j.val))
    (hb : StrictMono (fun j : Fin l => b j.val))
    (h : Set.range (fun j : Fin k => a j.val) = Set.range (fun j : Fin l => b j.val)) :
    k = l ∧ ∀ j < k, a j = b j := by
  have eq := (Equiv.ofInjective _ ha.injective).trans
    ((Equiv.cast (congrArg (fun S => {x // x ∈ S}) h)).trans (Equiv.ofInjective _ hb.injective).symm)
  have e : k = l := by simpa using Fintype.card_congr eq
  subst l
  exact ⟨rfl, fun j hj => congrFun ((ha.range_inj hb).mp h) ⟨j,hj⟩⟩

private theorem child_range (e : Match m i ω τ ℓ)
    {w : Word} (hw : w ∈ ball τ m) (b : Bool) (x : Fin n) :
    x ∈ Set.range (fun j : Fin (τ (w,b)) => ℓ (w ++ [(b,j.val)])) ↔
      ω (arc w b (ℓ w) x) = true ∧ ¬ Parent ℓ w b x := by
  rw [e.neighbors w hw]
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨Or.inr ⟨_,j.isLt,rfl⟩,?_⟩
    rintro ⟨_,u,a,h,e'⟩
    have hu : u ∈ ball τ m := parent_mem (a := a) (h ▸ hw)
    have eu := e.inj (ball_mono τ (Nat.le_succ m) hu)
      (mem_snoc.mpr ⟨hw,j.isLt⟩) e'
    have h₁ := congrArg List.length h
    have h₂ := congrArg List.length eu
    simp only [List.length_append, List.length_cons, List.length_nil] at h₁ h₂
    omega
  · rintro ⟨h,hp⟩
    obtain ⟨j,hj,rfl⟩ := h.resolve_left hp
    exact ⟨⟨j,hj⟩,rfl⟩

private theorem child_eq (e : Match m i ω τ ℓ) (e' : Match m i ω σ f)
    (s : Sorted m τ ℓ) (s' : Sorted m σ f) (hk : k ≤ m)
    (h : ∀ w ∈ ball τ k, w ∈ ball σ k ∧ ℓ w = f w)
    {w : Word} (hw : w ∈ ball τ k) (b : Bool) :
    τ (w,b) = σ (w,b) ∧ ∀ j < τ (w,b), ℓ (w ++ [(b,j)]) = f (w ++ [(b,j)]) := by
  have ht := ball_mono τ hk hw
  have hu := ball_mono σ hk (h w hw).1
  refine count_eq (a := fun j => ℓ (w ++ [(b,j)])) (b := fun j => f (w ++ [(b,j)]))
    (s w ht b) (s' w hu b) ?_
  ext x
  rw [child_range e ht, child_range e' hu, (h w hw).2]
  refine and_congr_right fun _ => not_congr (and_congr_right fun _ => ?_)
  exact exists_congr fun u => exists_congr fun a => and_congr_right fun eu => by
    rw [(h u (parent_mem (a := a) (eu ▸ hw))).2]

theorem sorted_unique (e : Match m i ω τ ℓ) (e' : Match m i ω σ f)
    (s : Sorted m τ ℓ) (s' : Sorted m σ f) :
    σ ∈ cylinder m τ ∧ ∀ w ∈ ball τ (m+1), ℓ w = f w := by
  have eq (k : ℕ) (hk : k ≤ m+1) : ∀ w ∈ ball τ k, w ∈ ball σ k ∧ ℓ w = f w := by
    induction k with
    | zero => simpa [ball] using e.root.trans e'.root.symm
    | succ k ih =>
      intro w
      specialize ih (by omega)
      refine List.reverseRecOn (motive := fun w => w ∈ ball τ (k+1) →
        w ∈ ball σ (k+1) ∧ ℓ w = f w) w (fun _ => ⟨nil_mem _ _,e.root.trans e'.root.symm⟩) ?_
      rintro u ⟨b,j⟩ _ hu
      obtain ⟨hw,hj⟩ := mem_snoc.mp hu
      obtain ⟨hc,he⟩ := child_eq e e' s s' (by omega) ih hw b
      exact ⟨mem_snoc.mpr ⟨(ih u hw).1, hc ▸ hj⟩,he j hj⟩
  exact ⟨fun _ hw b => (child_eq e e' s s' le_rfl (eq m (Nat.le_succ m)) hw b).1.symm,
    fun w hw => (eq _ le_rfl w hw).2⟩

theorem finiteEvent_disjoint (i : Fin n) (h : σ ∉ cylinder m τ) :
    Disjoint (finiteEvent m i τ) (finiteEvent m i σ) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨ℓ,e,s⟩ ⟨f,e',s'⟩
  exact h (sorted_unique e e' s s').1

end SpectralEdge.Neighborhood
end
