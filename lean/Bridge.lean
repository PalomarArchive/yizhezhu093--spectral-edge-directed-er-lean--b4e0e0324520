module

public import Cavity
public import Moment
public import Support
public import Transport
public import OrderStatistics

/-!
## Interface between the Poisson recursion, weight comparison and spectral edge

These are conditional theorems, not a construction of the operator on the PGW
tree. Each input about the tree, its limit and the finite matrices is explicit.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge
open MeasureTheory ProbabilityTheory Filter Topology
open OrderStatistics Radial

variable {d s η F : ℝ}

/-- The count law, independence and the radial formula, on the same sample
space as the actual moments in Section 6.6. -/
structure PoissonRoot (S : Moment.Samples d s η) (F : ℝ) : Prop where
  count : ∀ n, S.P.real {ω | S.N ω = n} =
    Real.exp (-d) * d^n / (n.factorial : ℝ)
  measurable : ∀ i, Measurable (S.Y i)
  iid : iIndepFun S.Y S.P
  independent : IndepFun S.N (fun ω i => S.Y i ω) S.P
  radial : (∫ ω, S.pair ω ∂S.P) = F

/-- Equation (6.2), before averaging, follows from the two root formulas. -/
theorem pair_share (S : Moment.Samples d s η) (ω : S.Ω) (hv : 0 < S.V ω) :
    s*S.X ω / S.V ω = S.pair ω := by
  unfold Moment.Samples.X Moment.Samples.pair
  rw [← mul_div_assoc, mul_comm s, mul_div_assoc, mul_div_cancel_left₀ _ hv.ne']

theorem expected_pair_share (S : Moment.Samples d s η) (h : PoissonRoot S F)
    (hv : ∀ ω, 0 < S.V ω) : (∫ ω, s*S.X ω / S.V ω ∂S.P) = F := by
  simp_rw [fun ω => pair_share S ω (hv ω)]
  exact h.radial

/-- In particular, the Laplace identity used in the formal noncollapse
proof is derived from independent Poisson marks, not a second input. -/
def PoissonRoot.law {S : Moment.Samples d s η} (h : PoissonRoot S F) (hs : 0 < s) :
    Cavity.Law d s η F where
  Ω := S.Ω
  P := S.P
  U := S.U
  V := S.V
  measU := S.measU
  measV := S.measV
  nonnegU := S.nonnegU
  nonnegV := S.nonnegV
  independent := S.independent
  same := S.same
  laplace := by
    intro t ht
    have he := (S.same.comp (Cavity.cap_meas t)).integral_eq
    refine he.symm.trans ?_
    exact Cavity.compound_poisson_cap (X := S.X) S.measN h.measurable S.measU
      (S.measV.div (measurable_const.add (S.measU.mul S.measV))) S.nonnegU
      (S.x_nonneg hs) h.count h.iid (fun i => (S.mark_law i).symm)
      h.independent S.sum_U ht
  radial := by
    have hn ω := mul_nonneg (S.nonnegU ω) (S.nonnegV ω)
    have hi : Integrable S.pair S.P := by
      have hm : Measurable S.pair :=
        measurable_const.div (measurable_const.add (S.measU.mul S.measV))
      apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      refine Eventually.of_forall fun ω => ?_
      have hp := add_pos_of_pos_of_nonneg hs (hn ω)
      rw [Real.norm_eq_abs, Moment.Samples.pair, abs_of_pos (div_pos hs hp)]
      exact (div_le_one hp).mpr (le_add_of_nonneg_right (hn ω))
    have he (ω) : Cavity.deficit s (S.U ω) (S.V ω) = 1-S.pair ω := by
      unfold Cavity.deficit Moment.Samples.pair
      have hp := add_pos_of_pos_of_nonneg hs (hn ω)
      field_simp
      ring
    simp_rw [he]
    rw [integral_sub (integrable_const _) hi, h.radial, integral_const,
      probReal_univ, one_smul]

/-- At one radius: noncollapse implies that any extracted limiting law
has positive mass away from zero. This compactness and Portmanteau step
is explicitly *required* from the caller, not inferred from the data. -/
structure AtRadius (d r : ℝ) (f : ℝ → ℝ) where
  sample : ∀ η : ℝ, 0 < η → Moment.Samples d (r^2) η
  law : ∀ η hη, PoissonRoot (sample η hη) (f η)
  root : Moment.RootLaw d (r^2)
  cdf_eq : ∀ η hη δ, root.cdf η δ = (sample η hη).cdf δ
  compactness : (∃ δ β η₀ : ℝ, 0 < δ ∧ 0 < β ∧ 0 < η₀ ∧
    ∀ η (hη : 0 < η), η < η₀ →
      β ≤ (sample η hη).P.real {ω | δ ≤ (sample η hη).X ω}) → Moment.Extracts root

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
  obtain ⟨δ, β, η₀, hδ, hβ, h₀, hnc⟩ := Cavity.noncollapse hd hp hs
  have he : Moment.Extracts A.root :=
    A.compactness ⟨δ, β, η₀, hδ, hβ, h₀,
      fun η hη hlt => hnc hη hlt ((A.law η hη).law hp)⟩
  obtain ⟨α, ρ, B, ha, ha', hρ, _, hb⟩ :=
    Moment.uniform_bounds_integrals (zero_lt_one.trans hd) hp he A.sample A.cdf_eq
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

variable {μ : Measure ℂ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Lists Ω}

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

/-- The support and order-statistic conclusions, conditional on the
unconstructed tree inputs, weak convergence and the upper spectral bound.
The arrays are indexed from zero, so j = 1 means the second eigenvalue. -/
theorem conditional_support_and_edge [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hd : 1 < d) (tree : TreeInputs d μ) (hs : Sorted L)
    (hw : WeakInProbability P L μ) (hu : UpperTail P L (Real.sqrt d)) :
    {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
      (∀ j : ℕ, 1 ≤ j →
        TendstoInMeasure P (fun n ω => modulus L n ω j) atTop (fun _ => Real.sqrt d)) := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  have hin := disk_in_support hp tree.rotational (strict_radial_growth hd tree)
  constructor
  · ext z
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    exact ⟨outer_containment hs hw hu z, hin z⟩
  · exact fun j hj => spectral_edge_in_measure hp hs hw hu hin j hj

end SpectralEdge
end
