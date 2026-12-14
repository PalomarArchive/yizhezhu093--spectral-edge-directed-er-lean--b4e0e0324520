module

public import PositiveTrace

/-! # Regularized mean potentials without convergence of shifted laws

For fixed η the mean potential is bounded on both sides. Its upper
limit in n has the same radial derivative as any cluster point, since
the *increments* converge. Taking an upper limit will allow a one-sided
Fatou argument for logarithmic losses.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment MeanGreen
open Regularized ProfileLimit

variable {d η R : ℝ} {z : ℂ} {n : ℕ}

def val (η : ℝ) (z : ℂ) (ω : Ω n) := ∫ t, value η t ∂ν z ω

def mean (d η : ℝ) (z : ℂ) (n : ℕ) := ∫ ω, val η z ω ∂law d n

def upper (d η : ℝ) (z : ℂ) := limsup (mean d η z) atTop

theorem val_eq (η : ℝ) (z : ℂ) (ω : Ω n) :
    val η z ω = Jacobi.potential (shifted z ω) η := integral_ν _ _ _

theorem val_bounds (hn : 0 < n) (hη : 0 < η) (hR : 0 < R) (z : ℂ) (ω : Ω n) :
    Real.log η ≤ val η z ω ∧
      val η z ω ≤ R + η + (∫ t, t^2 ∂ν z ω) / R := by
  haveI := probability_ν hn z ω
  have h0 : (∫ _ : ℝ, Real.log η ∂ν z ω) = Real.log η := by simp
  have h1 (t : ℝ) : value η t ≤ R + η + t^2/R := by
    apply (value_bounds hη t).2.trans
    rcases le_total |t| R with h|h
    · exact (add_le_add h le_rfl).trans (le_add_of_nonneg_right (by positivity))
    have hh := (le_div_iff₀ hR).mpr
      (show |t| * R ≤ t^2 by nlinarith [sq_abs t, mul_le_mul_of_nonneg_left h (abs_nonneg t)])
    linarith
  constructor
  · exact h0.ge.trans (integral_mono (integrable_ν _ _ _) (integrable_ν _ _ _)
      (fun t => (value_bounds hη t).1))
  · have h := integral_mono (integrable_ν z ω _) (integrable_ν z ω _) h1
    rw [integral_add (integrable_ν _ _ _) (integrable_ν _ _ _), integral_const,
      probReal_univ, one_smul, integral_div] at h
    exact h

theorem bounded (hd : 0 ≤ d) (hη : 0 < η) (z : ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (mean d η z) ∧
    IsBoundedUnder (· ≤ ·) atTop (mean d η z) := by
  constructor
  · apply isBoundedUnder_of_eventually_ge (a := Real.log η)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite
      (fun ω => (val_bounds hn hη one_pos z ω).1)
    simpa [mean] using h
  · apply isBoundedUnder_of_eventually_le (a := 1+η+2*(d+‖z‖^2))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite
      (fun ω => (val_bounds hn hη one_pos z ω).2)
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_div, div_one] at h
    exact h.trans (add_le_add le_rfl (second_moment_bound hd z n))

theorem increment_limit {f g : ℕ → ℝ} {a : ℝ}
    (hl : IsBoundedUnder (· ≥ ·) atTop f) (hu : IsBoundedUnder (· ≤ ·) atTop f)
    (h : Tendsto (fun n => g n - f n) atTop (𝓝 a)) :
    limsup g atTop = limsup f atTop + a := by
  let v := fun n => g n - f n
  have he : f+v = g := funext fun n => add_sub_cancel _ _
  have h₁ := le_limsup_add hu hl.isCoboundedUnder_le h.isBoundedUnder_le h.isBoundedUnder_ge
  have h₂ := limsup_add_le h.isBoundedUnder_ge h.isBoundedUnder_le hl.isCoboundedUnder_le hu
  rw [h.liminf_eq, show f + (fun n => g n - f n) = g from he] at h₁
  rw [h.limsup_eq, add_comm _ f, show f + (fun n => g n - f n) = g from he,
    add_comm] at h₂
  exact le_antisymm h₂ h₁

def radial (d r η : ℝ) := primitive (upper d η 0) (slope d η) r

theorem direction (hd : 0 ≤ d) (ht : TraceLimit d) (hη : 0 < η)
    (z : ℂ) : upper d η z = radial d ‖z‖ η := by
  obtain ⟨w,hw,he⟩ := Radial.direction z
  have h := MeanGreen.increment ht hη hw ‖z‖
  have hi : Tendsto (fun n => mean d η z n - mean d η 0 n) atTop
      (𝓝 (primitive 0 (slope d η) ‖z‖)) := by
    simpa only [mean, val_eq, prof, ← he, Complex.ofReal_zero, zero_mul] using h
  obtain ⟨hl,hu⟩ := bounded hd hη 0
  have hh := increment_limit (g := mean d η z) hl hu hi
  simpa only [radial, upper, primitive, zero_add] using hh

theorem derivative (ht : TraceLimit d) : LocalRadial.TreeDerivative d (radial d) := by
  intro η hη r hr
  have h := primitive_deriv (upper d η 0) (lip d hη (norm_one (α := ℂ)))
    (ht η hη 1 norm_one) r
  rw [show slope d η r = TreeSpace.regular d r η / r from by rw [MeanGreen.slope, abs_of_pos hr]] at h
  exact h

end SpectralEdge.Envelope
end
