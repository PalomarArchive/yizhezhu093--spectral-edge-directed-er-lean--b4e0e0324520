module

public import EnvelopePoint

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment LogKernel ModelEdge
open LogLimit Regularized Truncation Hermitization
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z : ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem good_unfloored (hn : 0 < n) (ω : Ω n) (hdet : (shifted z ω).det ≠ 0)
    (hδ : 0 < δ) (hR : 1 ≤ R) (he : 0 < η)
    (hη : η ≤ min (1/2) (δ * Real.exp (-R)))
    (h : (∫⁻ t, smallLog R t ∂ν z ω) ≤ ENNReal.ofReal δ) :
    val η z ω ≤ average (kernel z) ω + 2 * δ := by
  haveI := probability_ν hn z ω
  let f := fun t => value η t - Real.log t - δ
  let g := fun t => max (f t) 0
  have hg : ENNReal.ofReal (∫ t, g t ∂ν z ω) ≤ ENNReal.ofReal δ := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_ν _ _ _)
      (ae_of_all _ (fun t => le_max_right (f t) 0))]
    refine (lintegral_mono (fun t => ?_)).trans h
    change ENNReal.ofReal (max (f t) 0) ≤ smallLog R t
    rcases le_total (f t) 0 with h|h
    · rw [max_eq_right h, ENNReal.ofReal_zero]
      exact zero_le
    rw [max_eq_left h]
    exact point_loss hδ hR he hη t
  have hf := (integral_mono (integrable_ν z ω f) (integrable_ν z ω g)
    (fun t => le_max_left _ _)).trans ((ENNReal.ofReal_le_ofReal_iff hδ.le).mp hg)
  have hi := regular_identity ω hdet
  have hi' : average (kernel z) ω = ∫ t, Real.log t ∂ν z ω := hi.1.trans hi.2
  unfold f at hf
  rw [integral_sub (integrable_ν _ _ _) (integrable_ν _ _ _),
      integral_sub (integrable_ν _ _ _) (integrable_ν _ _ _), integral_const,
      probReal_univ, one_smul, ← hi'] at hf
  unfold val
  linarith

theorem good_sample (hn : 0 < n) (ω : Ω n) (hdet : (shifted z ω).det ≠ 0)
    (hδ : 0 < δ) (hR : 1 ≤ R) (he : 0 < η)
    (hη : η ≤ min (1/2) (δ * Real.exp (-R)))
    (h : (∫⁻ t, smallLog R t ∂ν z ω) ≤ ENNReal.ofReal δ) (k : ℝ) :
    val η z ω ≤ average (floored k z) ω + 2 * δ := by
  exact (good_unfloored hn ω hdet hδ hR he hη h).trans
    (add_le_add (sandwich ω hdet η k).2 le_rfl)

theorem expectation {c B : ℝ} {A : Set (Ω n)} {f e : Ω n → ℝ}
    (h : ∀ ω, f ω ≤ c + e ω + B * A.indicator 1 ω) :
    (∫ ω, f ω ∂law d n) ≤ c + (∫ ω, e ω ∂law d n) + B * (law d n).real A := by
  have hi := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_indicator_one (Set.to_countable A).measurableSet] at hi
  exact hi

end SpectralEdge.Envelope
end
