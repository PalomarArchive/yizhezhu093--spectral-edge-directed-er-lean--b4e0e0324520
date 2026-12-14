module

public import WindowLaw
public import BoundedWeak
public import RadialCDF
public import ManuscriptRotation

/-!
# The spectral edge of sparse directed Erdős–Rényi graphs

This is the entry point for the matrix statements. The sole parameter
assumption in `results` is 1 < d. No weak-limit, small-singular-value
or local-convergence hypothesis is taken as an input.

The convergence assertion with complex test functions uses a sum over
the actual characteristic roots with multiplicities. In `Edge`, index 1
is the second eigenvalue (the indices in Lean begin at zero).
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Verified
open MeasureTheory Filter Topology Bernoulli ModelEdge Radial
variable {d r : ℝ} {μ : Measure ℂ}

/-- The deterministic measure is constructed from the actual sequence of laws. -/
theorem limiting_measure (hd : 1 < d) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ Weak d μ :=
  ESD.exists_weak hd (Plant.small_log hd)

/-- In particular, the support statement refers to a unique limit law. -/
theorem unique_limit (hd : 1 < d) :
    ∃! μ : Measure ℂ, IsProbabilityMeasure μ ∧ Weak d μ := by
  obtain ⟨μ,hm,hw⟩ := limiting_measure hd
  refine ⟨μ,⟨hm,hw⟩,?_⟩
  rintro ν ⟨hn,hv⟩
  have hu := actual_upper hd
  have hs := Plant.small_log hd
  refine LogKernel.unique (c := 0) (LogKernel.support_bound hv hu)
    (LogKernel.support_bound hw hu) ?_
  filter_upwards [Envelope.limit_ae hd hv hu hs,Envelope.limit_ae hd hw hu hs]
    with z h₁ h₂
  rw [add_zero]
  exact tendsto_nhds_unique h₁ h₂

/-- Support for any limiting probability measure, as in Theorem 1. -/
theorem theorem_one [IsProbabilityMeasure μ] (hd : 1 < d) (hw : Weak d μ) :
    {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
    IsGreatest ((fun z : ℂ => ‖z‖) '' {z | supported μ z}) (Real.sqrt d) := by
  have h := Plant.small_log hd
  exact Manuscript.support hd hw (actual_upper hd)
    (Manuscript.rotation hd hw h) (Manuscript.radial_limit hd hw h)

/-- The edge criterion of Section 4 for the canonical Poisson tree. -/
theorem criterion [IsProbabilityMeasure μ] (hd : 1 < d) (hw : Weak d μ)
    (hr : 0 < r) (hc : ContinuousAt (cdf μ) r) :
    cdf μ r = 1 ↔ ∀ δ : ℝ, 0 < δ →
      Tendsto (fun η => (TreeSpace.law d).real {ω | δ ≤ TreeSpace.limit r η ω})
        (𝓝[>] 0) (𝓝 0) :=
  Manuscript.edge_criterion hd (Manuscript.radial_limit hd hw (Plant.small_log hd)) hr hc

/-- Main statement, the fixed-index corollary and the lower bound on
the atom at zero, with the hypothesis on d as the only input. -/
theorem results (hd : 1 < d) :
    (∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ Weak d μ ∧ StrongTests d μ ∧
      rotational μ ∧ Manuscript.RadialLimit d μ ∧
      {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
      IsGreatest ((fun z : ℂ => ‖z‖) '' {z | supported μ z}) (Real.sqrt d) ∧
      ENNReal.ofReal (Real.exp (-d)) ≤ μ {0}) ∧
    Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0)) := by
  obtain ⟨μ,hm,hw⟩ := limiting_measure hd
  have hs := Plant.small_log hd
  have hr := Manuscript.rotation hd hw hs
  have hl := Manuscript.radial_limit hd hw hs
  have ht := theorem_one hd hw
  exact ⟨⟨μ,hm,hw,complex_tests hw,hr,hl,ht.1,ht.2,zero_atom hd hw⟩,
    Manuscript.corollary hd hw (actual_upper hd) hr hl⟩

/-- Corollary, in one-based indexing as in the paper. -/
theorem spectral_edge (hd : 1 < d) {j : ℕ} (hj : 2 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω | ε < |radius ω (j-1) - Real.sqrt d|}) atTop (𝓝 0) :=
  (results hd).2.1 (j-1) (by omega) ε hε

end SpectralEdge.Verified
end
