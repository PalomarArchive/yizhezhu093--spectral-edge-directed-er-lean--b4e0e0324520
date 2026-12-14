module

public import EnvelopeLower

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment LogKernel ModelEdge
open LogLimit Regularized Truncation Hermitization
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z : ℂ} {μ : Measure ℂ}

def smallBad (z : ℂ) (R δ : ℝ) (n : ℕ) : Set (Ω n) :=
  {ω | ENNReal.ofReal δ < ∫⁻ t, smallLog R t ∂ν z ω}

theorem choose_cutoff (hs : SmallLog d z) (hδ : 0 < δ)
    (hp : Tendsto (fun n => law d n (bad μ R δ z n)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 < B) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ᶠ n in atTop,
      B * (law d n).real (bad μ R δ z n ∪ smallBad z S δ n) ≤ δ := by
  have hq : 0 < ENNReal.ofReal (δ/B) := ENNReal.ofReal_pos.mpr (by positivity)
  have ht := ENNReal.half_pos hq.ne'
  obtain ⟨S,hS,hS'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hs δ hδ).eventually_lt_const ht)).exists
  refine ⟨S,hS,?_⟩
  filter_upwards [hp.eventually_lt_const ht, eventually_lt_of_limsup_lt hS'] with n h₁ h₂
  exact prob_cost hB hδ ((measure_union_le _ _).trans
    ((add_le_add h₁.le h₂.le).trans_eq (ENNReal.add_halves _)))

theorem from_above (hd : 0 ≤ d)
    (hdet : ∀ (n : ℕ) (ω : Ω n), (shifted z ω).det ≠ 0)
    (hs : SmallLog d z) (hδ : 0 < δ) (hc : |cut μ R z - Hole.L μ z| ≤ δ)
    (hp : Tendsto (fun n => law d n (bad μ R δ z n)) atTop (𝓝 0)) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), upper d η z ≤ Hole.L μ z + 6*δ := by
  let T := 1 + 2*(d+‖z‖^2)/δ
  have hT : 0 < T := by unfold T; positivity
  let B := T + 1 + |Hole.L μ z|
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨S,hS,hb⟩ := choose_cutoff hs hδ hp hB
  have hx : 0 < min (1/2) (δ * Real.exp (-S)) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
    with η he he'
  change 0 < η at he
  have hη := (show η < min (1/2) (δ * Real.exp (-S)) from he').le
  refine limsup_le_of_le (bounded hd he z).1.isCoboundedUnder_le ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hb] with n hn hn'
  let A := bad μ R δ z n ∪ smallBad z S δ n
  have hpoint (ω : Ω n) :
      val η z ω ≤ Hole.L μ z + 4*δ + (∫ t, t^2 ∂ν z ω)/T +
        B * A.indicator 1 ω := by
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h, Pi.one_apply, mul_one]
      unfold B
      linarith [(val_bounds hn he hT z ω).2, neg_le_abs (Hole.L μ z), (le_min_iff.mp hη).1]
    rw [indicator_of_notMem h, mul_zero, add_zero]
    have hf : |average (floored R z) ω - cut μ R z| ≤ δ := not_lt.mp (not_or.mp h).1
    have hl := good_sample hn ω (hdet n ω) hδ hS he hη (not_lt.mp (not_or.mp h).2) R
    have hnn : 0 ≤ (∫ t, t^2 ∂ν z ω)/T :=
      div_nonneg (integral_nonneg (fun t => sq_nonneg t)) hT.le
    linarith [(abs_le.mp hf).2, (abs_le.mp hc).2]
  have hh := expectation (d := d) hpoint
  rw [integral_div] at hh
  have ha : (∫ ω, ∫ t, t^2 ∂ν z ω ∂law d n)/T ≤ δ := by
    rw [div_le_iff₀ hT]
    apply (second_moment_bound hd z n).trans
    unfold T
    rw [mul_add δ 1, mul_one, mul_div_cancel₀ _ hδ.ne']
    linarith
  change B * (law d n).real A ≤ δ at hn'
  exact hh.trans ((add_le_add (add_le_add le_rfl ha) hn').trans_eq (by ring))

end SpectralEdge.Envelope
end
