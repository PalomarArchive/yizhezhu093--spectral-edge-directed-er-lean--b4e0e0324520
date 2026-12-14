module

public import MeanGreen
public import NoHole
public import ProfileLimit
public import PotentialMean

/-! ## From the mean resolvent to the limiting log potential

An anchor at an arbitrary good shift suffices. First subtract the value at
zero on each ray. Integrating the uniformly Lipschitz derivatives then gives
a common radial increment. One good shift fixes the additive constant;
we never ask for convergence of the unregularized log potential at zero.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.MeanGreen
open MeasureTheory Set Filter Topology Metric Regularized ProfileLimit

variable {d η x : ℝ} {w : ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

def slope (d η x : ℝ) : ℝ := TreeSpace.regular d |x| η / x

/-- The mean of a bounded diagonal-pair resolvent observable. -/
def TraceLimit (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ w : ℂ, ‖w‖ = 1 → ∀ x : ℝ,
    Tendsto (fun n => drv d η w n x) atTop (𝓝 (slope d η x))

theorem increment (ht : TraceLimit d) (hη : 0 < η) (hw : ‖w‖ = 1) (x : ℝ) :
    Tendsto (fun n => prof d η w n x - prof d η w n 0) atTop
      (𝓝 (primitive 0 (slope d η) x)) := by
  refine primitive_tendsto (f := fun n t => prof d η w n t - prof d η w n 0)
    (fun n t => (deriv d hη w n t).sub_const _) (lip d hη hw) (ht η hη w hw) ?_ x
  simpa only [sub_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

def anchor (d η : ℝ) : ℝ := limUnder atTop (fun n => prof d η 1 n 0)

theorem anchor_limit (hd : 0 ≤ d) (hs : ShiftInputs d) (ht : TraceLimit d)
    (hη : 0 < η) (w : ℂ) :
    Tendsto (fun n => prof d η w n 0) atTop (𝓝 (anchor d η)) := by
  obtain ⟨z, σ, hσ, hz, _⟩ := hs.exists
  obtain ⟨v, hv, he⟩ := Radial.direction z
  have h : Tendsto (fun n => prof d η v n ‖z‖) atTop
      (𝓝 (∫ t, value η t ∂σ)) := by
    unfold prof
    simp only [← he]
    exact PotentialMean.matrix_limit hd hz hη
  have h' := h.sub (increment ht hη hv ‖z‖)
  simp only [sub_sub_cancel, prof, Complex.ofReal_zero, zero_mul] at h'
  unfold anchor prof
  simp only [Complex.ofReal_zero, zero_mul]
  rw [h'.limUnder_eq]
  exact h'

def profile (d r η : ℝ) := primitive (anchor d η) (slope d η) r

theorem ray_limit (hd : 0 ≤ d) (hs : ShiftInputs d) (ht : TraceLimit d)
    (hη : 0 < η) (hw : ‖w‖ = 1) (x : ℝ) :
    Tendsto (fun n => prof d η w n x) atTop (𝓝 (profile d x η)) :=
  primitive_tendsto (deriv d hη w) (lip d hη hw) (ht η hη w hw)
    (anchor_limit hd hs ht hη w) x

theorem tree_derivative (ht : TraceLimit d) :
    LocalRadial.TreeDerivative d (profile d) := by
  intro η hη r hr
  have hh := primitive_deriv (anchor d η) (lip d hη (norm_one (α := ℂ)))
    (ht η hη 1 norm_one) r
  rw [show slope d η r = TreeSpace.regular d r η / r from by
    rw [slope, abs_of_pos hr]] at hh
  exact hh

theorem matrix_potential (hd : 0 ≤ d) (hs : ShiftInputs d) (ht : TraceLimit d) :
    MatrixPotential d (profile d) := by
  filter_upwards [hs] with z hz
  obtain ⟨σ,hσ,hz,_⟩ := hz
  obtain ⟨v,hv,he⟩ := Radial.direction z
  intro η hη ε hε
  have hm := ray_limit hd hs ht hη hv ‖z‖
  unfold prof at hm
  simp only [← he] at hm
  rw [tendsto_nhds_unique hm (PotentialMean.matrix_limit hd hz hη)]
  exact Regularized.matrix_limit hd hz hη ε hε

theorem conclusions (hd : 1 < d) (hw : ModelEdge.Weak d μ) (hu : ModelEdge.Upper d)
    (hs : ShiftInputs d) (ht : TraceLimit d) :
    {z : ℂ | Radial.supported μ z} = closedBall 0 (Real.sqrt d) ∧
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => Bernoulli.law d n {ω | ModelEdge.proportion r ω < b}) atTop (𝓝 0)) ∧
    ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} :=
  LocalRadial.matrix_conclusions hd hw hu hs
    (matrix_potential (zero_lt_one.trans hd).le hs ht) (tree_derivative ht)

end SpectralEdge.MeanGreen
end
