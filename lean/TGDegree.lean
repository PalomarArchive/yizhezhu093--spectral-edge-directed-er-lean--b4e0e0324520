import TGWords
import TGSide

/-! ## A measurable bound on all offspring counts in a finite ball -/
noncomputable section
namespace SpectralEdge.TreeGreen
open Neighborhood TreeSpace Finset MeasureTheory Filter Topology
variable {m : ℕ} {τ : Ω} {v : Word} {d η K : ℝ}

theorem mem_meas (m : ℕ) (v : Word) : MeasurableSet {τ | v ∈ ball τ m} := by
  induction m generalizing v with
  | zero =>
    by_cases hv : v = []
    · simp [hv]
    · simp [ball, hv]
  | succ m ih =>
    refine List.reverseRecOn
      (motive := fun w => MeasurableSet {τ | w ∈ ball τ (m+1)}) v (by simp) ?_
    rintro u ⟨b,j⟩ _
    simp only [mem_snoc, Set.setOf_and]
    exact (ih u).inter ((measurable_pi_apply (u,b)) (show MeasurableSet {x : ℕ | j < x}
      from Set.to_countable _ |>.measurableSet))

def degree (m : ℕ) (τ : Ω) :=
  (((ball τ m).sup (fun w => max (τ (w,false)) (τ (w,true))) : ℕ) : ℝ)

theorem degree_nonneg (m : ℕ) (τ : Ω) : 0 ≤ degree m τ := Nat.cast_nonneg _

theorem le_degree (hv : v ∈ ball τ m) (b : Bool) :
    (τ (v,b) : ℝ) ≤ degree m τ := by
  apply Nat.cast_le.mpr
  apply le_trans _ (le_sup hv)
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem degree_meas (m : ℕ) : Measurable (degree m) := by
  let f (v : Word) (τ : Ω) : ℝ :=
    if v ∈ ball τ m then ((max (τ (v,false)) (τ (v,true)) : ℕ) : ℝ) else 0
  have hle (τ : Ω) (v : Word) : f v τ ≤ degree m τ := by
    dsimp only [f]
    split
    · exact Nat.cast_le.mpr (le_sup (f := fun w => max (τ (w,false)) (τ (w,true))) ‹_›)
    · exact degree_nonneg _ _
  have heq : degree m = fun τ => ⨆ v, f v τ := by
    ext τ
    apply le_antisymm _ (ciSup_le (hle τ))
    have hb : BddAbove (Set.range (fun v => f v τ)) := ⟨degree m τ,
      by rintro _ ⟨v,rfl⟩; exact hle τ v⟩
    have hm := exists_mem_eq_sup (ball τ m) ⟨[], nil_mem _ _⟩
      (fun w => max (τ (w,false)) (τ (w,true)))
    obtain ⟨v,hv,he⟩ := hm
    have hh := le_ciSup (f := fun u => f u τ) hb v
    simpa [f, hv, degree, he] using hh
  rw [heq]
  apply Measurable.iSup
  intro v
  have hm (b : Bool) : Measurable (fun τ : Ω => τ (v,b)) := measurable_pi_apply _
  have hc : Measurable (fun n : ℕ => (n : ℝ)) := .of_discrete
  exact Measurable.ite (mem_meas m v) (hc.comp ((hm false).sup (hm true))) measurable_const

theorem good_word (h : Good K τ) (hv : v ∈ ball τ m) :
    ∀ k, GoodAt K v.length k (subtree τ v) := by
  refine List.reverseRecOn
    (motive := fun w => w ∈ ball τ m → ∀ k, GoodAt K w.length k (subtree τ w))
    v (by simpa [Good] using (fun _ : [] ∈ ball τ m => h)) ?_ hv
  rintro u ⟨b,j⟩ ih hu k
  have hi := (mem_snoc.mp (ball_mono τ (Nat.le_succ m) hu)).2
  have hc := ih (parent_mem hu) (k+1)
  rw [GoodAt] at hc
  simpa [branch_subtree] using hc b j (by simpa using hi)

theorem degree_bound (hK : 0 < K) (h : Good K τ) (m : ℕ) :
    degree m τ ≤ K*((m:ℝ)+1) := by
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup (ball τ m) ⟨[], nil_mem _ _⟩
      (fun w => max (τ (w,false)) (τ (w,true)))
  rw [degree, he, Nat.cast_max]
  have h0 := good_word h hv 0
  rw [GoodAt] at h0
  simp only [count_subtree] at h0
  exact (max_le (h0 _) (h0 _)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Nat.cast_le.mpr (length_le hv)) _) hK.le)

def step (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

def err (η : ℝ) (m : ℕ) (τ : Ω) : ℝ :=
  Real.sqrt (2*charge η (step m)*degree m τ*(1/η^2)/η)

theorem err_meas (η : ℝ) (m : ℕ) : Measurable (err η m) :=
  (((measurable_const.mul (degree_meas m)).mul_const _).div_const _).sqrt

theorem err_limit (hd : 1 < d) (he : 0 < η) :
    ∀ᵐ τ ∂law d, Tendsto (fun m => err η m τ) atTop (𝓝 0) := by
  filter_upwards [good_ae hd] with τ hτ
  obtain ⟨K,hK,h⟩ := hτ
  have hl : Tendsto (fun m : ℕ => (4*K/η^4)/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun m =>
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun m => ?_) (show Tendsto (fun m : ℕ => Real.sqrt ((4*K/η^4)/((m:ℝ)+1)))
      atTop (𝓝 0) by simpa using hl.sqrt)
  apply Real.sqrt_le_sqrt
  have hh := degree_bound hK h m
  dsimp only [step, charge]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ η^4*((m:ℝ)+1) by positivity)]

end SpectralEdge.TreeGreen
end
