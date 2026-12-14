module

public import Regularized

/-!
# Identification of a deterministic radial profile

At every fixed positive regularization, uniqueness in probability compares
the profile with the integral against the limiting singular law. This
does not require a coupling across matrix sizes. The a.e. quantifier over
shifts precedes the quantifier over regularizations, so the same shift
can subsequently be used to pass to the limit η ↓ 0.
-/

@[expose] public section

namespace SpectralEdge.Regularized
open MeasureTheory Filter Bernoulli ModelMoment LogLimit
open scoped ENNReal Topology
noncomputable section

variable {d : ℝ} {ρ : Measure ℂ} {f : ℝ → ℝ → ℝ}

/-- Convergence in probability of the regularized potential of the actual
Bernoulli matrices, to a profile f(radius, regularization). -/
def MatrixPotential (d : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ z : ℂ ∂volume, ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω |
      ε < |(∑ i, value η (Hermitization.singular (shifted z ω) i)) / n - f ‖z‖ η|})
      atTop (𝓝 0)

/-- At each eligible shift it suffices to have some limiting probability
law, without a measurable choice as a function of the shift. -/
def ShiftInputs (d : ℝ) : Prop :=
  ∀ᵐ z : ℂ ∂volume, ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧
    WeakShift d z σ ∧ SmallLog d z

/-- Uniqueness in probability, on the changing finite sample spaces. -/
theorem unique_limit {X : ∀ n, Ω n → ℝ} {a b : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => law d n {ω | ε < |X n ω - a|}) atTop (𝓝 0))
    (hb : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => law d n {ω | ε < |X n ω - b|}) atTop (𝓝 0)) :
    a = b := by
  by_contra h
  let δ := |a-b| / 3
  have hp : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  have hlim := (ha δ hp).add (hb δ hp)
  have hfalse : (1:ℝ≥0∞) ≤ 0 + 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    apply le_trans _ (measure_union_le _ _)
    rw [← measure_univ (μ := law d n)]
    apply measure_mono
    intro ω _
    change δ < |X n ω - a| ∨ δ < |X n ω - b|
    by_contra! hle
    have hbad := (abs_sub_le a (X n ω) b).trans
      (add_le_add ((abs_sub_comm _ _).trans_le hle.1) hle.2)
    unfold δ at hp hbad
    linarith
  simp at hfalse

/-- The singular laws have disappeared from the conclusion. -/
theorem potential_ae [IsProbabilityMeasure ρ]
    (hd : 0 ≤ d) (hw : ModelEdge.Weak d ρ) (hu : ModelEdge.Upper d)
    (hs : ShiftInputs d) (hf : MatrixPotential d f) :
    ∀ᵐ z : ℂ ∂volume, Tendsto (f ‖z‖) (𝓝[>] 0)
      (𝓝 (∫ w, Real.log ‖z-w‖ ∂ρ)) := by
  filter_upwards [identify_regularized_ae hd hw hu, hs, hf] with z hz hshift hprofile
  obtain ⟨σ, hσ, hweak, hsmall⟩ := hshift
  apply (hz σ hσ hweak hsmall).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact unique_limit (X := fun n ω =>
    (∑ i, value η (Hermitization.singular (shifted z ω) i)) / n)
    (matrix_limit hd hweak hη) (hprofile η hη)

end
end SpectralEdge.Regularized
