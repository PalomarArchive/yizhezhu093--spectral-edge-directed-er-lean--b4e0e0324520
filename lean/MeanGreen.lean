module

public import GreenBounds

/-!
# The finite mean potential and its derivative

The sample spaces are finite separately at each n. Differentiation
therefore commutes with averaging by the finite sum rule. Averaging the
paired-entry bound leaves its Lipschitz constant unchanged.
-/

@[expose] public section

namespace SpectralEdge.MeanGreen
open MeasureTheory
noncomputable section

def prof (d η : ℝ) (w : ℂ) (n : ℕ) (x : ℝ) :=
  ∫ ω, Jacobi.potential (ModelMoment.shifted ((x:ℂ)*w) ω) η ∂Bernoulli.law d n

def drv (d η : ℝ) (w : ℂ) (n : ℕ) (x : ℝ) :=
  ∫ ω, BlockGreen.radial (Bernoulli.matrix ω) w η x ∂Bernoulli.law d n

theorem deriv (d : ℝ) {η : ℝ} (hη : 0 < η) (w : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (prof d η w n) (drv d η w n x) x := by
  change HasDerivAt (fun t => prof d η w n t) (drv d η w n x) x
  simp_rw [prof, drv, integral_fintype Integrable.of_finite, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro ω _
  exact (BlockGreen.radial_hasDerivAt (Bernoulli.matrix ω) w x hη).const_mul _

theorem lip (d : ℝ) {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ = 1)
    (n : ℕ) (x y : ℝ) :
    |drv d η w n x - drv d η w n y| ≤ (1/η^2) * |x-y| := by
  rw [drv, drv, ← integral_sub Integrable.of_finite Integrable.of_finite,
    ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := |x-y|/η^2) _).trans
  · rw [probReal_univ, mul_one, one_div, inv_mul_eq_div]
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact BlockGreen.radial_lipschitz (Bernoulli.matrix ω) hw hη x y

end
end SpectralEdge.MeanGreen
