module

public import Regularized

/-!
## Expectations of the matrix potentials

At a fixed positive regularization, convergence in probability upgrades
to convergence in mean. Outside the high-probability event the loss is
at most a constant depending on T plus the empirical second moment
divided by T. First send n to infinity, then take T large.
-/

@[expose] public section

namespace SpectralEdge.PotentialMean
open MeasureTheory Filter Bernoulli ModelMoment LogLimit
open scoped ENNReal Topology
noncomputable section

variable {d η T ε : ℝ} {z : ℂ} {σ : Measure ℝ} {n : ℕ}

private def B (T η c : ℝ) := T + η + |Real.log η| + |c|

private theorem value_bound (hη : 0 < η) (hT : 0 < T) (t c : ℝ) :
    |Regularized.value η t - c| ≤ B T η c + t^2 / T := by
  obtain ⟨hl, hu⟩ := Regularized.value_bounds hη t
  have ht : |t| ≤ T + t^2 / T := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hT]
    nlinarith [sq_abs t, sq_nonneg (|t| - T), sq_nonneg T]
  unfold B
  apply abs_le.mpr
  have hq : 0 ≤ t^2 / T := by positivity
  constructor
  · linarith [neg_le_abs (Real.log η), le_abs_self c]
  · linarith [abs_nonneg (Real.log η), neg_le_abs c]

private def err (η : ℝ) (z : ℂ) (c : ℝ) (ω : Ω n) :=
  |(∫ t, Regularized.value η t ∂ν z ω) - c|

private theorem sample_bound (hη : 0 < η) (hT : 0 < T)
    (hn : 0 < n) (z : ℂ) (c : ℝ) (ω : Ω n) :
    err η z c ω ≤ B T η c + (∫ t, t^2 ∂ν z ω) / T := by
  haveI := probability_ν hn z ω
  have hc : (∫ _ : ℝ, c ∂ν z ω) = c := by simp
  have hb : (∫ _ : ℝ, B T η c ∂ν z ω) = B T η c := by simp
  have he : (∫ t, Regularized.value η t ∂ν z ω) - c =
      (∫ t, Regularized.value η t - c ∂ν z ω) := by
    rw [integral_sub (integrable_ν _ _ _) (integrable_const _), hc]
  have hj : B T η c + (∫ t, t^2 ∂ν z ω) / T =
      ∫ t, B T η c + t^2 / T ∂ν z ω := by
    rw [integral_add (integrable_const _) (integrable_ν _ _ _), hb, integral_div]
  rw [err, he, hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (integrable_ν _ _ _)
    (integrable_ν _ _ _) ?_)
  intro t
  exact (Real.norm_eq_abs _).trans_le (value_bound hη hT t c)

private theorem average_bound (hd : 0 ≤ d) (hη : 0 < η) (hT : 0 < T)
    (hε : 0 < ε) (hn : 0 < n) (z : ℂ) (c : ℝ) :
    (∫ ω, err η z c ω ∂law d n) ≤
      ε + (law d n).real {ω | ε < err η z c ω} * B T η c + 2 * (d + ‖z‖^2) / T := by
  let E : Set (Ω n) := {ω | ε < err η z c ω}
  have hm : MeasurableSet E := (Set.to_countable E).measurableSet
  let m (ω : Ω n) := ∫ t, t^2 ∂ν z ω
  have hb (ω : Ω n) : err η z c ω ≤
      ε + E.indicator (fun _ => B T η c) ω + m ω / T := by
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      exact (sample_bound hη hT hn z c ω).trans
        (add_le_add (le_add_of_nonneg_left hε.le) le_rfl)
    · rw [Set.indicator_of_notMem h, add_zero]
      exact (le_of_not_gt h).trans (le_add_of_nonneg_right
        (div_nonneg (integral_nonneg (fun t => sq_nonneg _)) hT.le))
  refine (integral_mono Integrable.of_finite Integrable.of_finite hb).trans ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_div,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    integral_indicator_const _ hm, probReal_univ, one_smul, smul_eq_mul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (second_moment_bound hd z n) hT.le)

variable [IsProbabilityMeasure σ]

/-- Convergence in L¹ on the actual finite matrix ensembles. -/
theorem mean_abs_limit (hd : 0 ≤ d) (hw : WeakShift d z σ) (hη : 0 < η) :
    Tendsto (fun n => ∫ ω, |(∫ t, Regularized.value η t ∂ν z ω) -
      ∫ t, Regularized.value η t ∂σ| ∂law d n) atTop (𝓝 0) := by
  let c := ∫ t, Regularized.value η t ∂σ
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg (fun _ => abs_nonneg _))
  intro a ha
  let δ := a/3
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun T : ℝ => 2 * (d + ‖z‖^2) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨T,hT,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const hδ)).exists
  have hp : Tendsto (fun n => (law d n).real {ω | δ < err η z c ω}) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (Regularized.regularized_limit hd hw hη δ hδ)
  have hv := hp.mul_const (B T η c)
  rw [zero_mul] at hv
  filter_upwards [eventually_gt_atTop (0:ℕ), hv.eventually_lt_const hδ] with n hn hvn
  refine (average_bound hd hη hT hδ hn z c).trans_lt ?_
  have ha' : a = 3 * δ := by unfold δ; ring
  linarith only [ha', hsmall, hvn]

/-- At each fixed η > 0 the expected regularized logarithmic determinant
converges to the integral of the same test against the singular law. -/
theorem matrix_limit (hd : 0 ≤ d) (hw : WeakShift d z σ) (hη : 0 < η) :
    Tendsto (fun n => ∫ ω, (∑ i, Regularized.value η
      (Hermitization.singular (shifted z ω) i)) / n ∂law d n) atTop
      (𝓝 (∫ t, Regularized.value η t ∂σ)) := by
  let c := ∫ t, Regularized.value η t ∂σ
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze (mean_abs_limit hd hw hη)
    (fun _ => dist_nonneg) (fun n => ?_)
  let a (ω : Ω n) := ∫ t, Regularized.value η t ∂ν z ω
  have he : (∫ ω, a ω ∂law d n) - c = ∫ ω, a ω - c ∂law d n := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hb := norm_integral_le_integral_norm (μ := law d n) (fun ω => a ω - c)
  rw [← he] at hb
  simpa only [Real.dist_eq, Real.norm_eq_abs, a, c, integral_ν] using hb

/-- First take the matrix-size limit at fixed η, then let η tend to zero.
The small-log condition is invoked only for this second limit. -/
theorem identify_ae {ρ : Measure ℂ} [IsProbabilityMeasure ρ]
    (hd : 0 ≤ d) (hw : ModelEdge.Weak d ρ) (hu : ModelEdge.Upper d) :
    ∀ᵐ z ∂volume, ∀ σ : Measure ℝ, IsProbabilityMeasure σ →
      WeakShift d z σ → SmallLog d z →
      Tendsto (fun η => limUnder atTop (fun n =>
        ∫ ω, (∑ i, Regularized.value η (Hermitization.singular (shifted z ω) i)) / n
          ∂law d n)) (𝓝[>] 0) (𝓝 (∫ w, Real.log ‖z-w‖ ∂ρ)) := by
  filter_upwards [Regularized.identify_regularized_ae hd hw hu] with z hz
  intro σ hσ hs hl
  apply (hz σ hσ hs hl).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (matrix_limit hd hs hη).limUnder_eq.symm

end
end SpectralEdge.PotentialMean
