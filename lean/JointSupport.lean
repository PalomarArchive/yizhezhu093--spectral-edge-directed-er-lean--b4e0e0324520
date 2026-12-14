module

public import JointAssembly
public import Outer

/-! ## Disk support from the coupled Poisson recursion
No variational, transport, upper-eigenvalue, or small-ball estimates are inputs. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Joint
open MeasureTheory Filter Topology Radial

variable {d : ℝ} {μ : Measure ℂ}

/-- Two evaluations on the same branches. The limit condition is only at
continuity radii, and includes the exterior of the disk. -/
structure Representation (d : ℝ) (μ : Measure ℂ) where
  rotational : Radial.rotational μ
  reg : ℝ → ℝ → ℝ
  convergence : ∀ r : ℝ, 0 < r → ContinuousAt (cdf μ) r →
    Tendsto (reg r) (𝓝[>] 0) (𝓝 (cdf μ r))
  star : ∀ r u : ℝ, 0 < r → 0 < u → ∀ η : ℝ, 0 < η → Data d η (r,u)
  mean : ∀ r u hr hu η he i,
    let A := star r u hr hu η he
    (∫ ω, A.val i ω ∂A.P) = reg (coord i (r,u)) η

namespace Representation
variable (H : Representation d μ)

def atRadius (r u : ℝ) (hr : 0 < r) (hu : 0 < u) : Paper.AtRadius d r (H.reg r) where
  sample η he := (H.star r u hr hu η he).sample false
  law η he := (H.star r u hr hu η he).root false (H.mean r u hr hu η he false)

include H in
theorem growth (hd : 1 < d) (r u : ℝ) (hr : 0 < r) (hru : r < u) (hu : u < Real.sqrt d)
    (cr : ContinuousAt (cdf μ) r) (cu : ContinuousAt (cdf μ) u) : cdf μ r < cdf μ u := by
  have hsd := (Real.lt_sqrt hr.le).mp (hru.trans hu)
  have hpos := hr.trans hru
  let A := H.atRadius r u hr hpos
  have hf := H.convergence r hr cr
  have hg := H.convergence u hpos cu
  obtain ⟨α, ρ, B, ha, ha', hρ, hb⟩ := A.moment hd hr hsd
  refine LocalCompare.strict (B := B) hr hru hf hg (A.below_one hd hr hsd hf) ha ha' hρ ?_
  intro η he hη t ht ht'
  have hm := hb η he hη
  rw [Paper.AtRadius.negative, dif_pos he] at hm
  exact (H.star r u hr hpos η he).gain false true he hr hpos ht ht' ha ha'
    (H.mean r u hr hpos η he false) (H.mean r u hr hpos η he true) hm

include H in
theorem support [IsProbabilityMeasure μ] (hd : 1 < d) :
    {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  have hin := disk_in_support hp H.rotational (H.growth hd)
  ext z
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  refine ⟨Paper.outer_from_recursion hd ?_ z, hin z⟩
  intro r hr
  have hr' := hp.trans hr
  exact ⟨H.reg r, ⟨H.atRadius r r hr' hr'⟩, H.convergence r hr'⟩

include H in
theorem consequences [IsProbabilityMeasure μ] (hd : 1 < d) (hw : ModelEdge.Weak d μ) :
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => Bernoulli.law d n {ω | ModelEdge.proportion r ω < b}) atTop (𝓝 0)) ∧
    ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} ∧ (ModelEdge.Upper d → ModelEdge.Edge d) := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  have hin := disk_in_support hp H.rotational (H.growth hd)
  exact ⟨fun _ hr => ModelEdge.positive_proportion hw hin hr, ModelEdge.zero_atom hd hw,
    fun hu => ModelEdge.edge hd hw hu hin⟩

end Representation
end SpectralEdge.Joint
end
