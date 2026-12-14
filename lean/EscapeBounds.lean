module

public import Cavity

/-!
## Threshold estimates without invoking weak convergence of random variables

All estimates concern the same regularized law. They compare probabilities
and truncated first moments directly to differences of Laplace transforms.
-/

@[expose] public section

namespace SpectralEdge.EscapeBounds
open MeasureTheory ProbabilityTheory Cavity
noncomputable section

variable {d s η F t a x δ : ℝ}

lemma exp_third (hx : x ≤ 1) : (1:ℝ)/3 ≤ Real.exp (-x) := by
  have h : (5:ℝ)/6 ≤ Real.exp (-(1/6)) := by
    linarith only [Real.add_one_le_exp (-(1/6))]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/6) h 6
  rw [← Real.exp_nat_mul] at hp
  refine le_trans (b := (5/6 : ℝ)^6) (by norm_num) (hp.trans ?_)
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

lemma cap_half (hx : 1 ≤ x) : (1:ℝ)/2 ≤ 1 - Real.exp (-x) := by
  refine le_trans ?_ (rational_cap x (by linarith))
  apply (le_div_iff₀ (show 0 < 1 + x by linarith)).mpr
  linarith

lemma cap_diff (t x : ℝ) :
    cap 2 x - cap t x = Real.exp (-(t*x)) * (1 - Real.exp (-((2-t)*x))) := by
  unfold cap
  rw [mul_sub, mul_one, ← Real.exp_add, show -(t*x) + -((2-t)*x) = -(2*x) by ring]
  ring

lemma diff_nonneg (hx : 0 ≤ x) (ht : t ≤ 2) : 0 ≤ cap 2 x - cap t x := by
  unfold cap
  exact sub_nonneg.mpr (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht hx))) _)

lemma small_cap_gap (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ 6 * (cap 2 x - cap 1 x) := by
  have h : x / 2 ≤ 1 - Real.exp (-x) := by
    refine le_trans ?_ (rational_cap _ hx)
    exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  rw [cap_diff, show (2:ℝ) - 1 = 1 by norm_num, one_mul]
  linarith only [mul_le_mul (exp_third hx') h (by positivity : 0 ≤ x/2) (Real.exp_pos _).le]

lemma big_cap_gap (hx : 1 ≤ x) :
    1 ≤ cap 1 x + 6 * (cap 2 x - cap 1 x) := by
  rw [cap_diff, show (2:ℝ) - 1 = 1 by norm_num, one_mul]
  unfold cap
  rw [one_mul]
  linarith only [mul_le_mul_of_nonneg_left (cap_half hx) (Real.exp_pos (-x)).le,
    Real.exp_pos (-x)]

lemma inv_cap_gap (hx : 1 ≤ x) (ht : 0 < t) (ht' : t < 1) :
    x⁻¹ ≤ t + 6 * (cap 2 x - cap t x) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hdiff := diff_nonneg hx0.le (show t ≤ 2 by linarith)
  rcases le_total 1 (t*x) with h | h
  · have h1 : x⁻¹ ≤ t := by rw [← one_div, div_le_iff₀ hx0]; exact h
    linarith only [h1, hdiff]
  · have h1 : x⁻¹ ≤ 1 := by rw [← one_div, div_le_iff₀ hx0, one_mul]; exact hx
    have h2 : 1 ≤ (2-t)*x := by nlinarith
    have hh := mul_le_mul (exp_third h) (cap_half h2)
      (by norm_num : (0:ℝ) ≤ 1/2) (Real.exp_pos _).le
    rw [cap_diff]
    linarith only [h1, hh, ht]

variable (L : Law d s η F)

lemma cap_mean_U (a : ℝ) :
    (∫ ω, cap a (L.U ω) ∂L.P) = L.y a :=
  (L.same.comp (cap_meas a)).integral_eq

theorem small_ball (_hδ : 0 < δ) (ha : 0 < a) :
    L.P.real {ω | L.U ω ≤ δ} * (1-a*δ) ≤ 1 - L.y a := by
  let A := {ω | L.U ω ≤ δ}
  have hm : MeasurableSet A := measurableSet_le L.measU measurable_const
  have hc : Integrable (fun _ : L.Ω => (1:ℝ)) L.P := integrable_const _
  have h : A.indicator (fun _ => 1 - a*δ) ≤ fun ω => 1 - cap a (L.U ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact sub_le_sub_left ((cap_le_linear _ _).trans
        (mul_le_mul_of_nonneg_left hω ha.le)) _
    · rw [Set.indicator_of_notMem hω]
      exact sub_nonneg.mpr (cap_le_one _ _)
  have hi := integral_mono ((integrable_const _).indicator hm) (hc.sub (L.intU ha)) h
  simp only [Pi.sub_apply] at hi
  rw [integral_indicator_const _ hm, smul_eq_mul, integral_sub hc (L.intU ha),
    integral_const, probReal_univ, one_smul, cap_mean_U] at hi
  exact hi

theorem largeX (hs : 0 < s) : L.P.real {ω | 1 < L.X ω} ≤ L.u 1 + 6 * (L.u 2 - L.u 1) := by
  let A := {ω | 1 < L.X ω}
  have hm : MeasurableSet A := measurableSet_lt measurable_const L.X_meas
  have h : A.indicator (fun _ => (1:ℝ)) ≤
      fun ω => cap 1 (L.X ω) + 6 * (cap 2 (L.X ω) - cap 1 (L.X ω)) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact big_cap_gap (le_of_lt hω)
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (cap_nonneg one_pos (L.X_nonneg hs ω))
        (mul_nonneg (by norm_num) (diff_nonneg (L.X_nonneg hs ω) (by norm_num)))
  have h₁ := L.intX hs one_pos
  have h₂ := L.intX hs (by norm_num : (0:ℝ) < 2)
  have h₃ := (h₂.sub h₁).const_mul 6
  have hi := integral_mono ((integrable_const _).indicator hm) (h₁.add h₃) h
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, integral_add' h₁ h₃,
    integral_const_mul, integral_sub' h₂ h₁] at hi
  exact hi

theorem smallU : L.P.real {ω | L.U ω < 1} ≤ 1 - L.y 1 + 6 * (L.y 2 - L.y 1) := by
  let A := {ω | L.U ω < 1}
  have hm : MeasurableSet A := measurableSet_lt L.measU measurable_const
  have h : A.indicator (fun _ => (1:ℝ)) ≤
      fun ω => 1 - cap 1 (L.U ω) + 6 * (cap 2 (L.U ω) - cap 1 (L.U ω)) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      dsimp only
      linarith only [small_cap_gap (L.nonnegU ω) (le_of_lt hω), cap_le_linear 1 (L.U ω)]
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (sub_nonneg.mpr (cap_le_one _ _))
        (mul_nonneg (by norm_num) (diff_nonneg (L.nonnegU ω) (by norm_num)))
  have h₁ := L.intU one_pos
  have h₂ := L.intU (by norm_num : (0:ℝ) < 2)
  have h₃ := (h₂.sub h₁).const_mul 6
  have hc : Integrable (fun _ : L.Ω => (1:ℝ)) L.P := integrable_const _
  have hi := integral_mono (hc.indicator hm) ((hc.sub h₁).add h₃) h
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, integral_add' (hc.sub h₁) h₃,
    integral_const_mul, integral_sub' h₂ h₁, integral_sub' hc h₁, integral_const,
    probReal_univ, one_smul, cap_mean_U, cap_mean_U] at hi
  exact hi

theorem truncX (hs : 0 < s) :
    (∫ ω, if L.X ω ≤ 1 then L.X ω else 0 ∂L.P) ≤ 6 * (L.u 2 - L.u 1) := by
  have h₁ := L.intX hs one_pos
  have h₂ := L.intX hs (by norm_num : (0:ℝ) < 2)
  have hnon : 0 ≤ᵐ[L.P] (fun ω => if L.X ω ≤ 1 then L.X ω else 0) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Pi.zero_apply]
    split_ifs
    · exact L.X_nonneg hs ω
    · exact le_rfl
  have h : (fun ω => if L.X ω ≤ 1 then L.X ω else 0) ≤
      fun ω => 6 * (cap 2 (L.X ω) - cap 1 (L.X ω)) := by
    intro ω
    dsimp only
    split_ifs with hω
    · exact small_cap_gap (L.X_nonneg hs ω) hω
    · exact mul_nonneg (by norm_num) (diff_nonneg (L.X_nonneg hs ω) (by norm_num))
  have hi := integral_mono_of_nonneg hnon ((h₂.sub h₁).const_mul 6)
    (Filter.Eventually.of_forall h)
  rw [integral_const_mul, integral_sub' h₂ h₁] at hi
  exact hi

theorem truncInv (ht : 0 < t) (ht' : t < 1) :
    (∫ ω, if 1 ≤ L.U ω then (L.U ω)⁻¹ else 0 ∂L.P) ≤ t + 6 * (L.y 2 - L.y t) := by
  have h₁ := L.intU ht
  have h₂ := L.intU (by norm_num : (0:ℝ) < 2)
  have h₃ := (h₂.sub h₁).const_mul 6
  have hc : Integrable (fun _ : L.Ω => t) L.P := integrable_const _
  have hnon : 0 ≤ᵐ[L.P] (fun ω => if 1 ≤ L.U ω then (L.U ω)⁻¹ else 0) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Pi.zero_apply]
    split_ifs
    · exact inv_nonneg.mpr (L.nonnegU ω)
    · exact le_rfl
  have h : (fun ω => if 1 ≤ L.U ω then (L.U ω)⁻¹ else 0) ≤
      fun ω => t + 6 * (cap 2 (L.U ω) - cap t (L.U ω)) := by
    intro ω
    dsimp only
    split_ifs with hω
    · exact inv_cap_gap hω ht ht'
    · exact add_nonneg ht.le (mul_nonneg (by norm_num) (diff_nonneg (L.nonnegU ω) (by linarith)))
  have hi := integral_mono_of_nonneg hnon (hc.add h₃) (Filter.Eventually.of_forall h)
  rw [integral_add' hc h₃, integral_const_mul, integral_sub' h₂ h₁, integral_const,
    probReal_univ, one_smul, cap_mean_U, cap_mean_U] at hi
  exact hi

end
end SpectralEdge.EscapeBounds
