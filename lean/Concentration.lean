import FlipPotential
import BitVariance

/-!
# Concentration of regularized mean potentials

The n² coordinates contribute at most p/(nη)² each. Consequently
the absolute deviation from the mean tends to zero for every fixed
positive regularization, uniformly in the shift.
-/
noncomputable section
namespace SpectralEdge.Envelope
open Bernoulli MeasureTheory ModelMoment Filter Topology
variable {n : ℕ} {d η : ℝ}

private theorem square_mean (f : Ω n → ℝ) (d : ℝ) :
    (∫ ω, |f ω| ∂law d n)^2 ≤ ∫ ω, f ω ^ 2 ∂law d n := by
  let a := ∫ ω, |f ω| ∂law d n
  have h (ω : Ω n) : 2*a*|f ω| ≤ f ω ^ 2 + a^2 :=
    by nlinarith only [sq_nonneg (a-|f ω|),sq_abs (f ω)]
  have hi := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite h
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,measureReal_univ_eq_one,one_smul] at hi
  unfold a at hi
  linarith only [hi]

theorem deviation_bound (hd : 0 ≤ d) (he : 0 < η) (hn : 0 < n) (z : ℂ) :
    (∫ ω, |val η z ω - mean d η z n| ∂law d n)^2 ≤ (d/η^2)/n := by
  refine (square_mean (fun ω => val η z ω - mean d η z n) d).trans ?_
  have hf : BitAverage.Flip (1/η/n) (fun ω : Ω n => val η z ω) := flip_bound he z
  refine (BitAverage.variance d hf).trans ?_
  have h := n_prob hd n
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ η^2 * (n:ℝ)^2 by positivity)]

theorem concentrate (hd : 1 < d) (he : 0 < η) (z : ℂ) :
    Tendsto (fun n => ∫ ω, |val η z ω - mean d η z n| ∂law d n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (d/η^2)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually_lt_const (sq_pos_of_pos hε)]
    with n hn h'
  rw [Real.dist_eq,sub_zero]
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by
    rw [sq_abs]
    exact (deviation_bound (zero_lt_one.trans hd).le he hn z).trans_lt h')

end SpectralEdge.Envelope
end
