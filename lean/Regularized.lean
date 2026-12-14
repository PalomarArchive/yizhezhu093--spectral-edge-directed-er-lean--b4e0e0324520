module

public import LogMatch

/-!
# Regularized potentials

At fixed η > 0 only weak convergence of the shifted singular laws and
the proved second moment bound are needed. Small singular values matter
when sending η down to zero. We distinguish these limits explicitly.
-/

@[expose] public section

namespace SpectralEdge.Regularized
open MeasureTheory Filter Bernoulli ModelMoment LogLimit
open scoped ENNReal Topology
noncomputable section

variable {η d T : ℝ} {z : ℂ} {μ : Measure ℝ} {n : ℕ}

def value (η t : ℝ) := Real.log (t^2+η^2) / 2

private def C (d : ℝ) (z : ℂ) := 2 * (d+‖z‖^2)

private theorem moment_probability (hd : 0 ≤ d) (z : ℂ) (n : ℕ) (hT : 0 < T) :
    law d n {ω | T ≤ ∫ t, t^2 ∂ν z ω} ≤ ENNReal.ofReal (C d z / T) := by
  have hn : 0 ≤ᵐ[law d n] (fun ω => ∫ t, t^2 ∂ν z ω) :=
    Eventually.of_forall fun _ => integral_nonneg (fun t => sq_nonneg _)
  have h := (mul_meas_ge_le_integral_of_nonneg hn Integrable.of_finite T).trans
    (second_moment_bound hd z n)
  have h' : (law d n).real {ω | T ≤ ∫ t, t^2 ∂ν z ω} ≤ C d z / T := by
    rw [le_div_iff₀ hT, mul_comm]
    exact h
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal h'

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem moment_test (hd : 0 ≤ d) (hw : WeakShift d z μ) (k : ℕ) :
    (∫ t, min (k:ℝ) (t^2) ∂μ) ≤ C d z := by
  let f (t : ℝ) := min (k:ℝ) (t^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hb (t : ℝ) : |f t| ≤ k :=
    (abs_of_nonneg (le_min (Nat.cast_nonneg _) (sq_nonneg _))).trans_le (min_le_left _ _)
  let c := ∫ t, f t ∂μ
  by_contra! h
  let m := (c + C d z)/2
  have hC : 0 ≤ C d z := by unfold C; positivity
  have hm : C d z < m := by unfold m; change C d z < c at h; linarith
  have hmp := hC.trans_lt hm
  have hc : 0 < c-m := by unfold m; change C d z < c at h; linarith
  have hlim := (hw f hf ⟨k,hb⟩ _ hc).add
    (tendsto_const_nhds (x := ENNReal.ofReal (C d z / m)))
  have he : (1:ℝ≥0∞) ≤ 0 + ENNReal.ofReal (C d z / m) := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    apply le_trans _ (add_le_add le_rfl (moment_probability hd z n hmp))
    apply le_trans _ (measure_union_le _ _)
    rw [← measure_univ (μ := law d n)]
    apply measure_mono
    intro ω _
    change c-m < |(∫ t, f t ∂ν z ω) - c| ∨ m ≤ ∫ t, t^2 ∂ν z ω
    apply or_iff_not_imp_right.mpr
    intro hnot
    have hh : (∫ t, f t ∂ν z ω) < m :=
      (integral_mono (integrable_ν z ω f) (integrable_ν z ω (fun t => t^2))
        (fun t => min_le_right _ _)).trans_lt (not_le.mp hnot)
    exact lt_abs.mpr (Or.inr (by linarith))
  rw [zero_add] at he
  exact (not_le.mpr (ENNReal.ofReal_lt_one.mpr ((div_lt_one hmp).mpr hm))) he

/-- In particular the limiting singular law has a finite second moment;
no external moment formula is used. -/
theorem second_moment (hd : 0 ≤ d) (hw : WeakShift d z μ) :
    Integrable (fun t : ℝ => t^2) μ ∧
    (∫ t, t^2 ∂μ) ≤ 2 * (d+‖z‖^2) := by
  let g (k : ℕ) (t : ℝ) := ENNReal.ofReal (min (k:ℝ) (t^2))
  have hm (k : ℕ) : Measurable (g k) := by unfold g; fun_prop
  have hb (k : ℕ) : (∫⁻ t, g k t ∂μ) ≤ ENNReal.ofReal (C d z) := by
    have hi : Integrable (fun t : ℝ => min (k:ℝ) (t^2)) μ := by
      apply (integrable_const (k:ℝ)).mono'
        (show Continuous (fun t : ℝ => min (k:ℝ) (t^2)) by fun_prop).aestronglyMeasurable
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (sq_nonneg _))]
      exact min_le_left _ _
    have h := ENNReal.ofReal_le_ofReal (moment_test hd hw k)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
      le_min (Nat.cast_nonneg _) (sq_nonneg _))] at h
    exact h
  have he (t : ℝ) : liminf (fun k => g k t) atTop = ‖t^2‖ₑ := by
    apply Tendsto.liminf_eq
    apply EventuallyEq.tendsto
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (t^2))] with k hk
    unfold g
    rw [min_eq_right hk, Real.enorm_eq_ofReal (sq_nonneg _)]
  have hlim := lintegral_liminf_le (μ := μ) (u := atTop) hm
  simp_rw [he] at hlim
  have h : (∫⁻ t, ‖t^2‖ₑ ∂μ) ≤ ENNReal.ofReal (C d z) :=
    hlim.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hb)))
  have hi : Integrable (fun t : ℝ => t^2) μ :=
    ⟨by fun_prop, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * (d+‖z‖^2))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => sq_nonneg t)]
  simpa only [C, Real.enorm_eq_ofReal (sq_nonneg _)] using h

theorem value_continuous (hη : 0 < η) : Continuous (value η) := by
  unfold value
  exact (Continuous.log (by fun_prop) (fun _ => by positivity)).div_const _

theorem value_bounds (hη : 0 < η) (t : ℝ) :
    Real.log η ≤ value η t ∧ value η t ≤ |t| + η := by
  have h := Real.log_sqrt (by positivity : 0 ≤ t^2+η^2)
  have hp : 0 < Real.sqrt (t^2+η^2) := by positivity
  rw [value, ← h]
  constructor
  · apply Real.log_le_log hη
    exact (Real.le_sqrt hη.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  · apply (Real.log_le_sub_one_of_pos hp).trans
    apply (sub_le_self _ zero_le_one).trans
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) hη.le]⟩

private def cap (T η t : ℝ) := min (T+η) (value η t)

private theorem cap_bound (hη : 0 < η) (hT : 0 < T) (t : ℝ) :
    |cap T η t| ≤ (T+η)+|Real.log η| := by
  have h := (value_bounds hη t).1
  apply abs_le.mpr
  refine ⟨le_min ?_ ?_, (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  · linarith [abs_nonneg (Real.log η)]
  · linarith [neg_le_abs (Real.log η)]

private theorem cap_error (hη : 0 < η) (hT : 0 < T) (t : ℝ) :
    |value η t - cap T η t| ≤ t^2 / T := by
  unfold cap
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
  rcases le_total (value η t) (T+η) with h | h
  · rw [min_eq_right h, sub_self]
    positivity
  · rw [min_eq_left h, le_div_iff₀ hT]
    have hb := (value_bounds hη t).2
    have hh : T ≤ |t| := by linarith
    nlinarith [sq_abs t, mul_le_mul_of_nonneg_right hb hT.le,
      mul_le_mul_of_nonneg_left hh (abs_nonneg t)]

private theorem cap_integrable {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hη : 0 < η) (hT : 0 < T) : Integrable (cap T η) σ := by
  have hc : Continuous (cap T η) := continuous_const.min (value_continuous hη)
  apply (integrable_const ((T+η)+|Real.log η|)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]
    exact cap_bound hη hT t

theorem value_integrable {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hη : 0 < η) (hi : Integrable (fun t : ℝ => t^2) σ) :
    Integrable (value η) σ := by
  have hc := cap_integrable (σ := σ) hη zero_lt_one
  have he : Integrable (fun t => value η t - cap 1 η t) σ := by
    apply hi.mono' ((value_continuous hη).aestronglyMeasurable.sub hc.1)
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs]
    simpa using cap_error hη zero_lt_one t
  simpa [Pi.add_def] using he.add hc

private theorem integral_error {σ : Measure ℝ} (hη : 0 < η) (hT : 0 < T)
    (hv : Integrable (value η) σ) (hc : Integrable (cap T η) σ)
    (hi : Integrable (fun t : ℝ => t^2) σ) :
    |(∫ t, value η t ∂σ) - ∫ t, cap T η t ∂σ| ≤ (∫ t, t^2 ∂σ) / T := by
  rw [← integral_sub hv hc, ← integral_div, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hv.sub hc).norm (hi.div_const _)
  intro t
  exact (Real.norm_eq_abs _).trans_le (cap_error hη hT t)

/-- At any fixed positive regularization the actual shifted matrices
converge in probability. No small-singular-value estimate is required. -/
theorem regularized_limit (hd : 0 ≤ d) (hw : WeakShift d z μ) (hη : 0 < η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      ε < |(∫ t, value η t ∂ν z ω) - ∫ t, value η t ∂μ|}) atTop (𝓝 0) := by
  obtain ⟨hi,hb⟩ := second_moment hd hw
  apply ENNReal.tendsto_nhds_zero.mpr
  intro a ha
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have hp := ENNReal.half_pos ha.ne'
  have hlim : Tendsto (fun T : ℝ => C d z / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hprob : Tendsto (fun T : ℝ => ENNReal.ofReal (C d z / (δ*T))) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun T : ℝ => (C d z / δ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [div_div_eq_mul_div, div_mul_eq_div_div] using ENNReal.tendsto_ofReal hlim'
  obtain ⟨T,hT,ht,hp'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hlim.eventually_lt_const hδ).and (hprob.eventually_lt_const hp))).exists
  have hl := (integral_error hη hT (value_integrable hη hi) (cap_integrable hη hT) hi).trans
    ((div_le_div_of_nonneg_right hb hT.le).trans ht.le)
  have hc := hw (cap T η) (continuous_const.min (value_continuous hη))
    ⟨_,cap_bound hη hT⟩ δ hδ
  filter_upwards [hc.eventually_lt_const hp] with n hn
  have hm := (moment_probability hd z n (mul_pos hδ hT)).trans_lt hp'
  have hu := (measure_union_le _ _).trans_lt (ENNReal.add_lt_add hm hn)
  rw [ENNReal.add_halves] at hu
  apply le_trans _ hu.le
  apply measure_mono
  intro ω hω
  change δ*T ≤ (∫ t, t^2 ∂ν z ω) ∨
    δ < |(∫ t, cap T η t ∂ν z ω) - ∫ t, cap T η t ∂μ|
  by_contra! ho
  have hs := (integral_error hη hT (integrable_ν z ω _) (integrable_ν z ω _)
    (integrable_ν z ω _)).trans ((div_le_iff₀ hT).mpr ho.1.le)
  apply not_le.mpr (show ε < |(∫ t, value η t ∂ν z ω) - ∫ t, value η t ∂μ| from hω)
  apply (abs_sub_le _ (∫ t, cap T η t ∂ν z ω) _).trans
  have hle := (abs_sub_le (∫ t, cap T η t ∂ν z ω) (∫ t, cap T η t ∂μ)
    (∫ t, value η t ∂μ)).trans (add_le_add ho.2 ((abs_sub_comm _ _).trans_le hl))
  exact (add_le_add hs hle).trans_eq (by unfold δ; ring)

theorem at_zero (t : ℝ) : value 0 t = Real.log t := by
  simp [value, Real.log_pow]

theorem lower (η : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Real.log t ≤ value η t := by
  rw [← at_zero t, value, value, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
  exact div_le_div_of_nonneg_right (Real.log_le_log (sq_pos_of_ne_zero ht)
    (le_add_of_nonneg_right (sq_nonneg η))) (by norm_num)

theorem remove_regularization (hd : 0 ≤ d) (hw : WeakShift d z μ) (hl : SmallLog d z) :
    Tendsto (fun η => ∫ t, value η t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, Real.log t ∂μ)) := by
  have hi := (second_moment hd hw).1
  have hn := nonzero_ae hd hw hl
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => t^2 + 2 + ‖Real.log t‖) ?_ ?_
    ((hi.add (integrable_const 2)).add (log_integrable hd hw hl).norm) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (value_continuous hη).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with η hη hη'
    filter_upwards [hn] with t ht
    change 0 < η at hη
    change η < 1 at hη'
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · linarith [lower η ht, neg_le_abs (Real.log t), sq_nonneg t]
    · nlinarith [(value_bounds hη t).2, sq_abs t, sq_nonneg (|t|-1),
        abs_nonneg (Real.log t)]
  · filter_upwards [hn] with t ht
    have hc : ContinuousAt (fun η => value η t) 0 := by
      unfold value
      apply ContinuousAt.div_const
      apply ContinuousAt.log
      · fun_prop
      · simpa using (sq_pos_of_ne_zero ht).ne'
    simpa only [at_zero] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto

/-- Matrix formulation with all singular values counted with multiplicity. -/
theorem matrix_limit (hd : 0 ≤ d) (hw : WeakShift d z μ) (hη : 0 < η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      ε < |(∑ i, value η (Hermitization.singular (shifted z ω) i)) / n -
        ∫ t, value η t ∂μ|}) atTop (𝓝 0) := by
  simpa only [integral_ν] using regularized_limit hd hw hη ε hε

/-- Identify the η↓0 limit directly with the logarithmic potential
of the limiting eigenvalue measure. -/
theorem identify_regularized_ae {ρ : Measure ℂ} [IsProbabilityMeasure ρ]
    (hd : 0 ≤ d) (hw : ModelEdge.Weak d ρ) (hu : ModelEdge.Upper d) :
    ∀ᵐ z ∂volume, ∀ σ : Measure ℝ, IsProbabilityMeasure σ →
      WeakShift d z σ → SmallLog d z →
      Tendsto (fun η => ∫ t, value η t ∂σ) (𝓝[>] 0)
        (𝓝 (∫ w, Real.log ‖z-w‖ ∂ρ)) := by
  filter_upwards [LogKernel.identify_ae hd hw hu] with z hz
  intro σ hσ hs hl
  rw [hz.2 σ hσ hs hl]
  exact remove_regularization hd hs hl

end
end SpectralEdge.Regularized
