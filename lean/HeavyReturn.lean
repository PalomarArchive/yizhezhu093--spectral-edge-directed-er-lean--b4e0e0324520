module

public import WindowTransfer
public import HeavyTV

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

/-- The only estimate passed to this theorem concerns the auxiliary ensemble.
Total variation, the return to iid entries, and all spectral conclusions
below are proved in this development. -/
theorem from_heavy (hd : 1 < d)
    (hs : ∀ᵐ z : ℂ ∂volume, Bottom.window z (Heavy.mixture d)) :
    (∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ Weak d μ ∧
      {z : ℂ | Radial.supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
      IsGreatest ((fun z : ℂ => ‖z‖) '' {z | Radial.supported μ z}) (Real.sqrt d) ∧
      ENNReal.ofReal (Real.exp (-d)) ≤ μ {0}) ∧
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0)) := by
  exact from_window hd (hs.mono fun _ h => transfer_window (Heavy.tv hd) h)

end SpectralEdge.ESD
end
