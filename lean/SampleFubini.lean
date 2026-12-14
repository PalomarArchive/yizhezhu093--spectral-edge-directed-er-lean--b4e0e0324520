module

public import ProfileProb
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

/- Integrate pointwise-in-shift convergence in probability against a finite
measure. The resulting estimate permits a deterministic choice of matrices
even after conditioning on arbitrary events of nonvanishing probability. -/
variable {X : ∀ n : ℕ, Ω n → ℂ → ℝ} {g : ℂ → ℝ} {ρ : Measure ℂ} [IsFiniteMeasure ρ]

def failure (X : ∀ n : ℕ, Ω n → ℂ → ℝ) (g : ℂ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω n) :=
  {z | ε < |X n ω z - g z|}

theorem average_failure (hm : ∀ n, Measurable (Function.uncurry (X n)))
    (hg : Measurable g)
    (ht : ∀ᵐ z ∂ρ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => law d n {ω | ε < |X n ω z - g z|}) atTop (𝓝 0))
    (hδ : 0 < δ) :
    Tendsto (fun n => ∫⁻ ω, ρ (failure X g δ n ω) ∂law d n) atTop (𝓝 0) := by
  let S (n : ℕ) := {p : Ω n × ℂ | δ < |X n p.1 p.2 - g p.2|}
  have hS (n) : MeasurableSet (S n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hm n).sub (hg.comp measurable_snd)))

  let F (n : ℕ) (z : ℂ) := law d n {ω | δ < |X n ω z - g z|}
  have hme (n : ℕ) : Measurable (F n) :=
    measurable_measure_prodMk_right (hS n)
  have he (n) : (∫⁻ ω, ρ (failure X g δ n ω) ∂law d n) = ∫⁻ z, F n z ∂ρ :=
    (Measure.prod_apply (μ := law d n) (ν := ρ) (hS n)).symm.trans
      (Measure.prod_apply_symm (hS n))
  simp_rw [he]
  have hv := tendsto_lintegral_of_dominated_convergence (μ := ρ) (f := fun _ => 0)
    (fun _ => 1) hme (fun n => ae_of_all _ fun _ => prob_le_one)
    (by simp [measure_ne_top]) (ht.mono fun _ h => h δ hδ)
  simpa using hv

end SpectralEdge.ESD
end
