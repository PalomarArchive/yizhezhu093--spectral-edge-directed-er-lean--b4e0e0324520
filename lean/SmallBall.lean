module

public import ScalarSmall
public import SignProjection

/-! # Dimension-free anti-concentration for a vector Bernoulli sum -/

@[expose] public section

namespace SpectralEdge.SmallBall
open MeasureTheory Finset Bernoulli
noncomputable section

variable {n m : ℕ} {p b : ℝ}

private theorem scale {x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hxy : x ≤ y) :
    x * (10 / Real.sqrt (x*p)) ≤ y * (10 / Real.sqrt (y*p)) := by
  have hy := lt_of_lt_of_le hx hxy
  have he (t : ℝ) (ht : 0 < t) :
      t * (10 / Real.sqrt (t*p)) = 10 * Real.sqrt (t*p) / p := by
    have h : 0 < Real.sqrt (t*p) := by positivity
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  rw [he _ hx,he _ hy]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hxy hp.le)) (by norm_num)) hp.le

private def large (v : Fin n → Fin m → ℂ) (J : Finset (Fin n)) (b : ℝ) (σ : Signs m) :=
  J.filter (fun i => b/2 ≤ project σ (v i))

private theorem scalar_weight (v : Fin n → Fin m → ℂ) (z : Fin m → ℂ)
    (J I : Finset (Fin n)) (hJI : J ⊆ I)
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2) (σ : Signs m) :
    (large v J b σ).card * (bits (Fin n) p).real
      {ω | |project σ (fun j => z j + ∑ i ∈ I, if ω i then v i j else 0)| ≤ b/8} ≤
      J.card * (10 / Real.sqrt (J.card * p)) := by
  let K := large v J b σ
  by_cases hK : K.Nonempty
  · have hv (i : Fin n) (hi : i ∈ K) : b/2 ≤ (if i ∈ I then project σ (v i) else 0) := by
      have h := mem_filter.mp hi
      rw [if_pos (hJI h.1)]
      exact h.2
    have hx : 0 < (K.card : ℝ) := by exact_mod_cast card_pos.mpr hK
    have hxy : (K.card : ℝ) ≤ J.card := by exact_mod_cast card_le_card (filter_subset _ _)
    simp_rw [project_shift]
    exact le_trans (mul_le_mul_of_nonneg_left (scalar _ (project σ z) K hb hp hp' hK hv)
      hx.le) (scale hp hx hxy)
  · have h : large v J b σ = ∅ := not_nonempty_iff_eq_empty.mp hK
    rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity

private theorem projection_count (v : Fin n → Fin m → ℂ) (J : Finset (Fin n))
    (hb : 0 < b) (hv : ∀ i ∈ J, b^2 ≤ ∑ j, Complex.normSq (v i j)) :
    J.card * ((Fintype.card (Signs m) : ℝ) / 16) ≤
      ∑ σ, ((large v J b σ).card : ℝ) := by
  have h := sum_le_sum (s := J) (fun i hi => project_large hb _ (hv i hi))
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  simpa only [sum_boole,large] using h

private theorem weighted (x M b : ℝ) (hb : 0 < b) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ M) :
    b^2*r ≤ b^2 * (r * (if |x| ≤ b/8 then 1 else 0)) + (64 * M) * x^2 := by
  have hM := le_trans hr hr'
  split_ifs with h
  · simp only [mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · have hx : b^2 ≤ 64 * x^2 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ b/8 by positivity) (not_le.mp h).le 2
      rw [sq_abs] at hh
      linarith
    simp only [mul_zero,zero_add]
    linarith [mul_le_mul hx hr' hr (by positivity)]

private theorem projection_transfer (v : Fin n → Fin m → ℂ) (J : Finset (Fin n))
    (hb : 0 < b) (hv : ∀ i ∈ J, b^2 ≤ ∑ j, Complex.normSq (v i j))
    (y : Fin m → ℂ) (hy : ∑ j, Complex.normSq (y j) ≤ (b/1000)^2) :
    J.card * ((Fintype.card (Signs m) : ℝ) / 32) ≤ ∑ σ,
      (large v J b σ).card * (if |project σ y| ≤ b/8 then (1 : ℝ) else 0) := by
  have h := sum_le_sum (s := univ) fun σ =>
    fun _ => weighted (project σ y) J.card b hb (large v J b σ).card
      (Nat.cast_nonneg _) (by exact_mod_cast card_le_card (filter_subset _ _))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,(moments y).1] at h
  have hmc := mul_le_mul_of_nonneg_left (projection_count v J hb hv) (sq_nonneg b)
  have hc := mul_le_mul_of_nonneg_left hy (show 0 ≤ (J.card : ℝ) * Fintype.card (Signs m) by
    positivity)
  apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
  linarith [show 0 ≤ b^2 * J.card * Fintype.card (Signs m) by positivity]


/-- The small-ball bound is independent of the dimension of the projection.
Weighting each projection by the number of its large coefficients makes it unnecessary
to choose a particular direction or to condition on an auxiliary good event. -/
theorem bound (v : Fin n → Fin m → ℂ) (z : Fin m → ℂ)
    (J I : Finset (Fin n)) (hJ : J.Nonempty) (hJI : J ⊆ I)
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hv : ∀ i ∈ J, b^2 ≤ ∑ j, Complex.normSq (v i j)) :
    (Measure.pi (fun _ : Fin n => bit p 1)).real
      {ω | (∑ j, Complex.normSq (z j + ∑ i ∈ I, if ω i then v i j else 0)) ≤ (b/1000)^2} ≤
      2000 / Real.sqrt (J.card * p) := by
  let y (ω : Fin n → Bool) := fun j => z j + ∑ i ∈ I, if ω i then v i j else 0
  let E := {ω | (∑ j, Complex.normSq (y ω j)) ≤ (b/1000)^2}
  let S (σ : Signs m) := {ω | |project σ (y ω)| ≤ b/8}
  let L := (J.card : ℝ) * ((Fintype.card (Signs m) : ℝ) / 32)
  let μ := bits (Fin n) p
  have h (ω : Fin n → Bool) : L * E.indicator (1 : (Fin n → Bool) → ℝ) ω ≤
      ∑ σ, ((large v J b σ).card : ℝ) * (S σ).indicator 1 ω := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω,Pi.one_apply,mul_one]
      simpa only [Set.indicator,S,Set.mem_setOf_eq,Pi.one_apply] using
        projection_transfer v J hb hv (y ω) hω
    · rw [Set.indicator_of_notMem hω,mul_zero]
      refine sum_nonneg fun σ _ => mul_nonneg (Nat.cast_nonneg _) ?_
      simp only [Set.indicator,Pi.one_apply]
      split <;> norm_num
  have hi := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite h
  rw [integral_const_mul, integral_indicator_one (Set.to_countable _).measurableSet,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hi
  have hj : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hJ
  have hm : 0 < (Fintype.card (Signs m) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < L from mul_pos hj (div_pos hm (by norm_num)))
  refine le_trans hi (le_trans (sum_le_sum (g := fun _ => (J.card : ℝ) *
    (10 / Real.sqrt (J.card*p))) ?_) ?_)
  · intro σ _
    rw [integral_const_mul,integral_indicator_one (Set.to_countable _).measurableSet]
    exact scalar_weight v z J I hJI hb hp hp' σ
  · rw [sum_const,card_univ,nsmul_eq_mul]
    unfold L
    simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ (J.card : ℝ) * Fintype.card (Signs m) *
      (Real.sqrt (J.card*p))⁻¹ by positivity]

end
end SpectralEdge.SmallBall
