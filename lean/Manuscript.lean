module

public import TreeRadial

/-!
# Statements along the proof of the manuscript

This file uses the rotational/CDF route of the paper, not the alternative
harmonic-hole argument. The assumptions of the matrix conclusion are
deliberately visible. Indices for eigenvalue moduli are zero-based.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Manuscript
open MeasureTheory Set Filter Topology Radial TreeSpace Real

variable {d r u η t α : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- Lemma 10. The right side is the cost for the two endpoints together.
The moment is taken at the smaller radius on the same tree. -/
theorem comparison (hd : 1 < d) (hr : 0 < r) (hu : r < u) (he : 0 < η)
    (ht : 0 < t) (ht' : t < 1/2) (ha : 0 < α) (ha' : α < 1) :
    2 * log (u/r) * (regular d r η + t*(1-regular d r η) - regular d u η) ≤
      2*t^2 + t^(1+α)/α * ((TreeSpace.star hd hr (hr.trans hu) he).sample false).pairMoment α := by
  let A := TreeSpace.star hd hr (hr.trans hu) he
  have h := A.gain false true he hr (hr.trans hu) ht ht' ha ha'
    (pair_mean hd hr (hr.trans hu) he false) (pair_mean hd hr (hr.trans hu) he true)
    (le_refl ((A.sample false).pairMoment α))
  change t * (2*log (u/r)*(1-regular d r η) - (2*t + t^α/α*(A.sample false).pairMoment α)) ≤
    2*log (u/r)*(regular d u η-regular d r η) at h
  rw [Real.rpow_add ht, Real.rpow_one]
  dsimp [A] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- The CDF identification at continuity radii, as used in Sections 4–6.
This is an input from the operator and regularization arguments. -/
def RadialLimit (d : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ x : ℝ, 0 < x → ContinuousAt (cdf μ) x →
    Tendsto (regular d x) (𝓝[>] 0) (𝓝 (cdf μ x))

omit [IsProbabilityMeasure μ] in
theorem annular_gain (hd : 1 < d) (hl : RadialLimit d μ) (hr : 0 < r)
    (hu : r < u) (hs : u < Real.sqrt d) (cr : ContinuousAt (cdf μ) r)
    (cu : ContinuousAt (cdf μ) u) : cdf μ r < cdf μ u :=
  TreeSpace.growth hd hr hu (hu.trans hs) (hl r hr cr) (hl u (hr.trans hu) cu)

/-- Theorem 1, including the maximum, under the paper's radial inputs.
Only the interior continuity radii are used; outer containment follows
from the weak limit and the upper bound for the second modulus. -/
theorem support (hd : 1 < d) (hw : ModelEdge.Weak d μ) (hb : ModelEdge.Upper d)
    (hrot : rotational μ) (hl : RadialLimit d μ) :
    {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
    IsGreatest ((fun z : ℂ => ‖z‖) '' {z | supported μ z}) (Real.sqrt d) := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  have hin := disk_in_support hp hrot (fun _ _ h₁ h₂ h₃ =>
    annular_gain hd hl h₁ h₂ h₃)
  constructor
  · ext z
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    exact ⟨ModelEdge.outer hw hb z, hin z⟩
  · have h : ‖(Real.sqrt d : ℂ)‖ = Real.sqrt d := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    refine ⟨⟨(Real.sqrt d : ℂ), hin _ h.le, h⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ModelEdge.outer hw hb z hz

theorem corollary (hd : 1 < d) (hw : ModelEdge.Weak d μ) (hb : ModelEdge.Upper d)
    (hrot : rotational μ) (hl : RadialLimit d μ) :
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => Bernoulli.law d n {ω | ModelEdge.proportion r ω < b}) atTop (𝓝 0)) := by
  have hin : ∀ z : ℂ, ‖z‖ ≤ Real.sqrt d → supported μ z := by
    intro z hz
    change z ∈ {z | supported μ z}
    rw [(support hd hw hb hrot hl).1, Metric.mem_closedBall, dist_zero_right]
    exact hz
  exact ⟨ModelEdge.edge hd hw hb hin, fun _ hr => ModelEdge.positive_proportion hw hin hr⟩

end SpectralEdge.Manuscript
end
