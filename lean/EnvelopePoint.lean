module

public import Envelope

/-! # The regularization loss for a finite matrix -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment LogKernel ModelEdge
open LogLimit Regularized Truncation Hermitization
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z : ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem regular_ae : ∀ᵐ z : ℂ ∂volume, ∀ (n : ℕ) (ω : Ω n), (shifted z ω).det ≠ 0 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun ω => ?_
  have h : ∀ᵐ z : ℂ ∂volume, ∀ i : Fin n, z ≠ eig ω i := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    simp
  filter_upwards [h] with z hz
  rw [← norm_ne_zero_iff, shifted, shift_norm]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i))

theorem sandwich (ω : Ω n) (hdet : (shifted z ω).det ≠ 0) (η R : ℝ) :
    average (kernel z) ω ≤ val η z ω ∧
    average (kernel z) ω ≤ average (floored R z) ω := by
  have hs := norm_ne_zero_iff.mpr hdet
  have he := hs
  rw [det_singular] at hs
  rw [shifted, shift_norm] at he
  constructor
  · have h := regular_identity ω hdet
    apply (h.1.trans h.2).le.trans
    rw [val, integral_ν, integral_ν]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i hi => Regularized.lower η (Finset.prod_ne_zero_iff.mp hs i hi))
      (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i hi => Real.log_le_log ?_ (le_max_right _ _)
    exact lt_of_le_of_ne (norm_nonneg _) (Finset.prod_ne_zero_iff.mp he i hi).symm

theorem point_loss (hδ : 0 < δ) (hR : 1 ≤ R) (he : 0 < η)
    (hη : η ≤ min (1/2) (δ * Real.exp (-R))) (t : ℝ) :
    ENNReal.ofReal (value η t - Real.log t - δ) ≤ smallLog R t := by
  rw [smallLog]
  by_cases ht : |t| < Real.exp (-R)
  · rw [if_pos ((le_abs_self t).trans_lt ht), absLog]
    split
    · exact le_top
    apply ENNReal.ofReal_le_ofReal
    have h₁ : |t| ≤ 1/2 := by
      refine ht.le.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp R])
    have h₂ : value η t ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      apply Real.log_nonpos (by positivity)
      nlinarith [abs_le.mp h₁, (le_min_iff.mp hη).1]
    linarith [neg_le_abs (Real.log t)]
  have ha := lt_of_lt_of_le (Real.exp_pos _) (not_lt.mp ht)
  have hb := ((le_min_iff.mp hη).2).trans (mul_le_mul_of_nonneg_left (not_lt.mp ht) hδ.le)
  suffices h : value η t - Real.log t ≤ δ by
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)]
    exact zero_le
  rw [value, ← Real.log_sqrt (by positivity : 0 ≤ t^2+η^2), ← Real.log_abs t]
  have hs : Real.sqrt (t^2+η^2) ≤ |t| + η :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs t, mul_nonneg ha.le he.le]⟩
  apply (sub_le_sub (Real.log_le_log (by positivity) hs) le_rfl).trans
  rw [← Real.log_div (by positivity) ha.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ ha]
  linarith

end SpectralEdge.Envelope
end
