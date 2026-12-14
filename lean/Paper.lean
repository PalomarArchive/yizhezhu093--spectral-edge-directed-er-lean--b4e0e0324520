module

public import Uniform
public import CampbellPair
public import ModelEdge

@[expose] public section

noncomputable section
namespace SpectralEdge.Paper
open MeasureTheory ProbabilityTheory Filter Topology Radial
variable {d s η F : ℝ}

/-- Lemma 11: both estimates follow directly from the finite-η root laws.
No tightness, limiting law, two-point exclusion, or Campbell estimate is an input. -/
theorem small_positive_moment {f : ℝ → ℝ}
    (hd : 1 < d) (hs : 0 < s) (hsd : s < d)
    (S : ∀ e : ℝ, 0 < e → Moment.Samples d s e)
    (law : ∀ e he, PoissonRoot (S e he) (f e)) :
    ∃ α η₀ B : ℝ, 0 < α ∧ α < 1 ∧ 0 < η₀ ∧ 0 < B ∧
      ∀ e : ℝ, ∀ he : 0 < e, e < η₀ →
        (S e he).xMoment α ≤ B ∧ (S e he).pairMoment α ≤ B :=
  Profile.uniform_bounds hd hs hsd S law
    (fun e he => CampbellPair.bound (law e he) (zero_lt_one.trans hd) hs he)

structure AtRadius (d r : ℝ) (f : ℝ → ℝ) where
  sample : ∀ η : ℝ, 0 < η → Moment.Samples d (r^2) η
  law : ∀ η hη, PoissonRoot (sample η hη) (f η)

namespace AtRadius
variable {r : ℝ} {f : ℝ → ℝ} (A : AtRadius d r f)

def negative (η α : ℝ) : ℝ :=
  if hη : 0 < η then (A.sample η hη).pairMoment α else 0

include A in
theorem below_one (hd : 1 < d) (hr : 0 < r) (hs : r^2 < d)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 F)) : F < 1 :=
  Cavity.limit_lt_one hd (sq_pos_of_pos hr) hs (fun η hη =>
    (A.law η hη).law (sq_pos_of_pos hr)) hl

theorem moment (hd : 1 < d) (hr : 0 < r) (hs : r^2 < d) :
    ∃ α ρ B : ℝ, 0 < α ∧ α < 1 ∧ 0 < ρ ∧
      ∀ η : ℝ, 0 < η → η < ρ → A.negative η α ≤ B := by
  have hp := sq_pos_of_pos hr
  obtain ⟨α, ρ, B, ha, ha', hρ, _, hb⟩ :=
    small_positive_moment hd hp hs A.sample A.law
  refine ⟨α, ρ, B, ha, ha', hρ, fun η hη hη' => ?_⟩
  rw [negative, dif_pos hη]
  exact (hb η hη hη').2

end AtRadius
/-- Inputs not constructed from the directed Erdős–Rényi model here.
The data include a family of genuine probability spaces of branch sums
and the two local comparisons on the same feasible set at each η. -/
structure TreeInputs (d : ℝ) (μ : Measure ℂ) where
  rotational : Radial.rotational μ
  reg : ℝ → ℝ → ℝ
  convergence : ∀ r, 0 < r → r < Real.sqrt d → ContinuousAt (cdf μ) r →
    Tendsto (reg r) (𝓝[>] 0) (𝓝 (cdf μ r))
  atRadius : ∀ r, 0 < r → r < Real.sqrt d → AtRadius d r (reg r)
  transport : ∀ r u (hr : 0 < r) (hru : r < u) (hu : u < Real.sqrt d)
    (η : ℝ), 0 < η → Transport.Input r u (reg r η) (reg u η)
      ((atRadius r hr (hru.trans hu)).negative η)

variable {μ : Measure ℂ}

/-- The strict comparison at continuity radii, with no input monotonicity
or strict increase requirement on the regularizations. -/
theorem strict_radial_growth (hd : 1 < d) (tree : TreeInputs d μ)
    (r u : ℝ) (hr : 0 < r) (hru : r < u) (hu : u < Real.sqrt d)
    (cr : ContinuousAt (cdf μ) r) (cu : ContinuousAt (cdf μ) u) :
    cdf μ r < cdf μ u := by
  have hrd := hru.trans hu
  have hs : r^2 < d := (Real.lt_sqrt hr.le).mp hrd
  let A := tree.atRadius r hr hrd
  have h₁ := tree.convergence r hr hrd cr
  have h₂ := tree.convergence u (hr.trans hru) hu cu
  obtain ⟨α, ρ, B, ha, ha', hρ, hm⟩ := A.moment hd hr hs
  exact Variation.strict_comparison hr hru h₁ h₂ (A.below_one hd hr hs h₁)
    (fun η hη => (tree.transport r u hr hru hu η hη).compare) ha ha' hρ hm

/-- The conclusions for the actual Bernoulli matrix law. The missing
inputs are the tree realization, the limiting-measure identification,
and the upper tail. No limiting support or lower bound is assumed. -/
theorem conditional_support_and_edge [IsProbabilityMeasure μ]
    (hd : 1 < d) (tree : TreeInputs d μ)
    (hw : ModelEdge.Weak d μ) (hu : ModelEdge.Upper d) :
    {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
      ModelEdge.Edge d ∧
      (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
        Tendsto (fun n => Bernoulli.law d n {ω | ModelEdge.proportion r ω < b}) atTop (𝓝 0)) ∧
      ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  have hin := disk_in_support hp tree.rotational (strict_radial_growth hd tree)
  refine ⟨?_, ModelEdge.edge hd hw hu hin, fun _ hr => ModelEdge.positive_proportion hw hin hr,
    ModelEdge.zero_atom hd hw⟩
  ext z
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  exact ⟨ModelEdge.outer hw hu z, hin z⟩

end SpectralEdge.Paper
end
