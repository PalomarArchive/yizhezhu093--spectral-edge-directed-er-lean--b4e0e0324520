module

public import DerivativeBridge
public import CouplingLimit

/-! ## Reduction to strictly positive radii

The negative ray uses the opposite unit direction. At zero, cancellation
between opposite directions and the uniform finite matrix estimate suffice;
no assumption at zero or inverse moment of a singular matrix is used.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.MeanGreen
open MeasureTheory Set Filter Topology Metric Regularized CouplingLimit
variable {d η r : ℝ} {w : ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

def PositiveTrace (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ w : ℂ, ‖w‖ = 1 → ∀ r : ℝ, 0 < r →
    Tendsto (fun n => drv d η w n r) atTop (𝓝 (TreeSpace.regular d r η / r))

theorem opposite (d η : ℝ) (w : ℂ) (n : ℕ) (r : ℝ) :
    drv d η (-w) n (-r) = -drv d η w n r := by
  simp only [drv, BlockGreen.radial, Complex.ofReal_neg, neg_mul, mul_neg,
    Complex.neg_re, neg_neg, neg_div, integral_neg]

theorem at_origin (ht : PositiveTrace d) (hη : 0 < η) (hw : ‖w‖ = 1) :
    Tendsto (fun n => drv d η w n 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := ε * η^2 / 4
  have hr : 0 < r := by unfold r; positivity
  have hneg : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have he : (1 / η^2) * |0 - r| = ε / 4 := by
    rw [zero_sub, abs_neg, abs_of_pos hr]
    unfold r
    field_simp
  have hh := (ht η hη w hw r hr).sub (ht η hη (-w) hneg r hr)
  rw [sub_self] at hh
  filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with n hn
  have ha := lip d hη hw n 0 r
  have hb := lip d hη hneg n 0 r
  have ho := opposite d η w n 0
  rw [neg_zero] at ho
  rw [he, abs_le] at ha
  rw [he, ho, abs_le] at hb
  rw [Real.dist_eq, sub_zero, abs_lt] at hn ⊢
  constructor <;> linarith

theorem all_rays (ht : PositiveTrace d) : TraceLimit d := by
  intro η hη w hw x
  unfold slope
  rcases lt_trichotomy x 0 with hn | hz | hp
  · have hh := (ht η hη (-w) (by simpa using hw) (-x) (neg_pos.mpr hn)).neg
    simpa only [opposite, neg_neg, div_neg, abs_of_neg hn] using hh
  · subst x
    rw [div_zero]
    exact at_origin ht hη hw
  · rw [abs_of_pos hp]
    exact ht η hη w hw x hp

end SpectralEdge.MeanGreen
end
