module

public import EnvelopeUpper
public import TraceTheorem

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment LogKernel ModelEdge
open LogLimit Regularized Truncation Hermitization
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z : ℂ} {μ : Measure ℂ}
variable [IsProbabilityMeasure μ]

/-- The mean log-potential needs no convergence hypothesis on the shifted laws. -/
theorem limit_ae (hd : 1 < d) (hw : Weak d μ) (hu : Upper d)
    (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    ∀ᵐ z : ℂ ∂volume, Tendsto (radial d ‖z‖) (𝓝[>] 0) (𝓝 (Hole.L μ z)) := by
  have h₀ := (zero_lt_one.trans hd).le
  have htrace := Neighborhood.trace_limit hd
  filter_upwards [hs, regular_ae, joint_vanishes d μ, kernel_integrable_ae hw hu]
    with z hz hdet hj hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨k,hc,hp,hl⟩ := clipping hw hu hi hj hδ
  filter_upwards [self_mem_nhdsWithin, from_above h₀ hdet hz hδ hc hp] with η he he'
  change 0 < η at he
  rw [← direction h₀ htrace he z, Real.dist_eq, abs_lt]
  have h := from_below h₀ he hdet hδ hc hp hl
  constructor <;> linarith

/-- Support, fixed-index edge, many eigenvalues and a lower bound on the atom. -/
theorem conclusions (hd : 1 < d) (hw : Weak d μ) (hu : Upper d)
    (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    {z : ℂ | Radial.supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0)) ∧
    ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} := by
  have hin := LocalRadial.closed_disk hd (LogKernel.support_bound hw hu)
    (limit_ae hd hw hu hs) (derivative (Neighborhood.trace_limit hd))
  refine ⟨?_, ModelEdge.edge hd hw hu hin, fun _ hr => positive_proportion hw hin hr,
    zero_atom hd hw⟩
  ext z
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  exact ⟨ModelEdge.outer hw hu z, hin z⟩

end SpectralEdge.Envelope
end
