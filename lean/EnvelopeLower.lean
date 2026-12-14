module

public import EnvelopeClip
public import EnvelopeBounds

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment LogKernel ModelEdge
open LogLimit Regularized Truncation Hermitization
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z : ℂ} {μ : Measure ℂ}

theorem prob_cost {B : ℝ} (hB : 0 < B) (hδ : 0 < δ) {A : Set (Ω n)}
    (h : law d n A ≤ ENNReal.ofReal (δ/B)) :
    B * (law d n).real A ≤ δ := by
  rw [mul_comm, ← le_div_iff₀ hB, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem from_below (hd : 0 ≤ d) (he : 0 < η)
    (hdet : ∀ (n : ℕ) (ω : Ω n), (shifted z ω).det ≠ 0)
    (hδ : 0 < δ) (hc : |cut μ R z - Hole.L μ z| ≤ δ)
    (hp : Tendsto (fun n => law d n (bad μ R δ z n)) atTop (𝓝 0))
    (hl : ∃ᶠ n in atTop, (∫ ω, lossFn R z ω ∂law d n) ≤ δ) :
    Hole.L μ z - 4*δ ≤ upper d η z := by
  let B := 1 + |Hole.L μ z| + |Real.log η|
  have hB : 0 < B := by unfold B; positivity
  have hb := hp.eventually_lt_const (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < δ/B))
  refine le_limsup_of_frequently_le ?_ (bounded hd he z).2
  refine (((eventually_gt_atTop 0).and hb).and_frequently hl).mono ?_
  rintro n ⟨⟨hn,hn'⟩,hl'⟩
  have hpoint (ω : Ω n) :
      -val η z ω ≤ -(Hole.L μ z - 2*δ) + lossFn R z ω +
        B * (bad μ R δ z n).indicator 1 ω := by
    by_cases h : ω ∈ bad μ R δ z n
    · rw [indicator_of_mem h, Pi.one_apply, mul_one]
      unfold B lossFn
      linarith [(val_bounds hn he one_pos z ω).1, le_abs_self (Hole.L μ z),
        neg_le_abs (Real.log η), abs_nonneg (average (floored R z) ω - average (kernel z) ω)]
    rw [indicator_of_notMem h, mul_zero, add_zero]
    have hf : |average (floored R z) ω - cut μ R z| ≤ δ := not_lt.mp h
    unfold lossFn
    linarith [(sandwich ω (hdet n ω) η R).1, (abs_le.mp hf).1, (abs_le.mp hc).1,
      le_abs_self (average (floored R z) ω - average (kernel z) ω)]
  have hh := expectation (d := d) hpoint
  rw [integral_neg] at hh
  unfold mean
  linarith [prob_cost hB hδ hn'.le]

end SpectralEdge.Envelope
end
