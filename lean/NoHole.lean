module

public import LocalRadial
public import TreeMono
public import MatrixPotential

/-! ## An alternative link between the matrix and tree calculations

Only radiality of the regularized limiting potentials and their tree
derivative are used. There is no assumption of rotational invariance of
the limiting eigenvalue measure or of convergence of radial masses.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.LocalRadial
open MeasureTheory Set Filter Topology Metric TreeSpace Regularized

variable {d R : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ] {f : ℝ → ℝ → ℝ}

def TreeDerivative (d : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 < r →
    HasDerivAt (fun x => f x η) (regular d r η / r) r

theorem interior (hd : 1 < d) (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (hlim : ∀ᵐ w : ℂ ∂volume, Tendsto (f ‖w‖) (𝓝[>] 0) (𝓝 (Hole.L μ w)))
    (hder : TreeDerivative d f) (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ < Real.sqrt d) :
    Radial.supported μ z := by
  intro ε hε
  by_contra! hf
  have hzero := nonpos_iff_eq_zero.mp hf
  have hrad := radial_on hlim (Hole.continuous hR hzero)
  obtain ⟨a,C,k,ha,haz,he⟩ := Hole.affine hR hzero hε hz hrad
  have hpos := sub_pos.mpr haz
  have hl (x : ℝ) (hx : x ∈ Ioo (‖z‖-a) (‖z‖+a)) :
      Tendsto (regular d x) (𝓝[>] 0) (𝓝 k) :=
    Secant.limit hpos (fun η hη y hy => hder η hη y (hpos.trans hy.1))
      (fun η hη _ hy _ _ hyz => TreeSpace.mono hd hη (hpos.trans hy.1) hyz)
      (dense hlim he haz) hx
  obtain ⟨r,hr,hr'⟩ := exists_between (sub_lt_self ‖z‖ ha)
  have h₁ := hl r ⟨hr, hr'.trans (lt_add_of_pos_right _ ha)⟩
  have h₂ := hl ‖z‖ ⟨sub_lt_self _ ha, lt_add_of_pos_right _ ha⟩
  exact (lt_irrefl k) (growth hd (hpos.trans hr) hr' (hr'.trans hz') h₁ h₂)

theorem closed_disk (hd : 1 < d) (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (hlim : ∀ᵐ w : ℂ ∂volume, Tendsto (f ‖w‖) (𝓝[>] 0) (𝓝 (Hole.L μ w)))
    (hder : TreeDerivative d f) (z : ℂ) (hz : ‖z‖ ≤ Real.sqrt d) :
    Radial.supported μ z := by
  intro ε hε
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  obtain ⟨r,hr,hr'⟩ := exists_between (show max (‖z‖-ε) 0 < min (‖z‖+ε) (Real.sqrt d) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    have := norm_nonneg z
    constructor <;> constructor <;> linarith)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr'
  obtain ⟨w,hw,hdis⟩ := radial_point z h₂
  have hdist : dist w z < ε := by rw [hdis, abs_lt]; constructor <;> linarith
  have hw' := norm_pos_iff.mp (hw.symm ▸ h₂ : 0 < ‖w‖)
  have h := interior hd hR hlim hder w hw' (hw.trans_lt h₄)
  exact (h _ (sub_pos.mpr hdist)).trans_le (measure_mono (by
    intro v hv
    rw [mem_ball] at hv ⊢
    exact (dist_triangle v w z).trans_lt (by linarith)))

theorem matrix_conclusions (hd : 1 < d) (hw : ModelEdge.Weak d μ) (hu : ModelEdge.Upper d)
    (hs : ShiftInputs d) (hf : MatrixPotential d f) (hder : TreeDerivative d f) :
    {z : ℂ | Radial.supported μ z} = closedBall 0 (Real.sqrt d) ∧
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => Bernoulli.law d n {ω | ModelEdge.proportion r ω < b}) atTop (𝓝 0)) ∧
    ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} := by
  have hlim := potential_ae (zero_lt_one.trans hd).le hw hu hs hf
  have hin := closed_disk hd (LogKernel.support_bound hw hu) hlim hder
  refine ⟨?_, ModelEdge.edge hd hw hu hin, fun _ hr => ModelEdge.positive_proportion hw hin hr,
    ModelEdge.zero_atom hd hw⟩
  ext z
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  exact ⟨ModelEdge.outer hw hu z, hin z⟩

end SpectralEdge.LocalRadial
end
