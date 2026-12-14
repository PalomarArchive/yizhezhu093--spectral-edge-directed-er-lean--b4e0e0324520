module

public import ModelMoment
public import ModelEdge

/-!
# From weak convergence of singular laws to convergence of log potentials

Fix a complex shift. We assume weak convergence of the empirical singular
laws in probability and the small-singular-value estimate. The second moment
and the complementary tail bound are already proved in `ModelMoment`.

Absolute clipped logarithms transfer a uniform finite bound to the limit.
Fatou's lemma then excludes a zero atom and proves integrability. The same
tail estimate controls the truncation error and the probability that the
shifted matrix is singular. Each probability uses the actual size-n law.
-/

@[expose] public section

namespace SpectralEdge.LogLimit
open MeasureTheory Filter Bernoulli ModelMoment Truncation Hermitization
open scoped ENNReal Topology
noncomputable section

variable {d R K : ℝ} {z : ℂ} {μ : Measure ℝ} {n : ℕ}

/-- The weak convergence input at one shift, tested on bounded continuous
functions. No uniform integrability or limiting moment is part of this input. -/
def WeakShift (d : ℝ) (z : ℂ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ t, |f t| ≤ B) →
    ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω |
      ε < |(∫ t, f t ∂ν z ω) - ∫ t, f t ∂μ|}) atTop (𝓝 0)

/-- Extend the test to the whole real line by reflection. On [0,∞) this is
the log clipped to [-R,R], with value -R at 0. -/
def clip (R t : ℝ) : ℝ :=
  Real.log (max (Real.exp (-R)) (min (Real.exp R) |t|))

theorem clip_continuous (R : ℝ) : Continuous (clip R) := by
  apply Continuous.log
  · fun_prop
  · intro t
    exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'

theorem clip_zero (R : ℝ) : clip R 0 = -R := by
  have h : min (Real.exp R) |(0:ℝ)| ≤ Real.exp (-R) :=
    (min_le_right _ _).trans (by simpa using (Real.exp_pos (-R)).le)
  rw [clip, max_eq_left h, Real.log_exp]

theorem clip_eq {t : ℝ} (ht : t ≠ 0) :
    clip R t = max (-R) (min R (Real.log t)) := by
  apply Real.exp_injective
  rw [clip, Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)),
    Real.exp_strictMono.monotone.map_max, Real.exp_strictMono.monotone.map_min,
    ← Real.log_abs t, Real.exp_log (abs_pos.mpr ht)]

theorem clip_bound (hR : 0 ≤ R) (t : ℝ) : |clip R t| ≤ R := by
  by_cases ht : t = 0
  · rw [ht, clip_zero, abs_neg, abs_of_nonneg hR]
  rw [clip_eq ht, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_properties (hR : 0 ≤ R) {t : ℝ} (ht : t ≠ 0) :
    |clip R t| ≤ |Real.log t| ∧ |Real.log t - clip R t| ≤ |Real.log t| ∧
    (|Real.log t| ≤ R → clip R t = Real.log t) := by
  rw [clip_eq ht]
  rcases lt_or_ge (Real.log t) (-R) with h | h
  · have hn : Real.log t ≤ 0 := by linarith
    rw [min_eq_right (by linarith : Real.log t ≤ R), max_eq_left h.le,
      abs_neg, abs_of_nonneg hR, abs_of_nonpos hn, abs_of_nonpos (by linarith :
        Real.log t - -R ≤ 0)]
    exact ⟨by linarith, by linarith, by intro; linarith⟩
  rcases le_or_gt (Real.log t) R with h' | h'
  · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]
    exact ⟨le_rfl, abs_nonneg _, fun _ => rfl⟩
  · rw [min_eq_left h'.le, max_eq_right (by linarith : -R ≤ R),
      abs_of_nonneg hR, abs_of_nonneg (hR.trans h'.le),
      abs_of_pos (sub_pos.mpr h')]
    exact ⟨h'.le, by linarith, by intro; linarith⟩

private theorem clip_tail (hR : 0 ≤ R) (t : ℝ) :
    ‖Real.log t - clip R t‖ₑ ≤ logTail R t := by
  by_cases ht : t = 0
  · simp [ht, logTail, absLog]
  obtain ⟨_,he,hc⟩ := clip_properties hR ht
  simp only [logTail, absLog, if_neg ht, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR]
  split
  · exact ENNReal.ofReal_le_ofReal he
  · next h => simp [hc (not_lt.mp h)]

private theorem clip_majorant (hR : 0 ≤ R) (hK : 0 ≤ K) (t : ℝ) :
    ENNReal.ofReal |clip R t| ≤ ENNReal.ofReal K + logTail K t := by
  by_cases ht : t = 0
  · simp [ht, logTail, absLog]
  have h := (clip_properties hR ht).1
  simp only [logTail, absLog, if_neg ht, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hK]
  split
  · exact (ENNReal.ofReal_le_ofReal h).trans le_add_self
  · next h' =>
      rw [add_zero]
      exact ENNReal.ofReal_le_ofReal (h.trans (not_lt.mp h'))

private theorem clip_eventually {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ R : ℝ in atTop, clip R t = Real.log t := by
  filter_upwards [eventually_ge_atTop |Real.log t|] with R hR
  exact (clip_properties ((abs_nonneg _).trans hR) ht).2.2 hR

private theorem tails_small (hd : 0 ≤ d) (hsmall : SmallLog d z) {δ : ℝ} (hδ : 0 < δ)
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      law d n {ω | ENNReal.ofReal δ < ∫⁻ t, logTail R t ∂ν z ω} < a := by
  have h := ModelMoment.log_uniform_integrability hd hsmall δ hδ
  filter_upwards [h.eventually_lt_const ha] with R hR
  exact eventually_lt_of_limsup_lt hR

private theorem sample_clip_bound (hR : 0 ≤ R) (hK : 0 ≤ K) (hn : 0 < n)
    (ω : Ω n) (h : (∫⁻ t, logTail K t ∂ν z ω) ≤ ENNReal.ofReal 1) :
    (∫ t, |clip R t| ∂ν z ω) ≤ K + 1 := by
  letI := probability_ν hn z ω
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K + 1)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_ν z ω _)
    (Eventually.of_forall fun t => abs_nonneg _)]
  apply (lintegral_mono (μ := ν z ω) (clip_majorant hR hK)).trans
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add hK zero_le_one]
  exact add_le_add le_rfl h

/-- A single cutoff K yields a uniform bound for all target truncation
levels R. Otherwise the two exceptional events would cover the entire
sample space, though each has probability less than 1/2. -/
theorem bounded_clips (hd : 0 ≤ d) (hw : WeakShift d z μ)
    (hsmall : SmallLog d z) :
    ∃ B : ℝ, ∀ R : ℝ, 0 ≤ R → (∫ t, |clip R t| ∂μ) ≤ B := by
  have hp := ENNReal.half_pos (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
  obtain ⟨K, hK, htail⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and (tails_small hd hsmall zero_lt_one hp)).exists
  refine ⟨K+1, fun R hR => ?_⟩
  let c := ∫ t, |clip R t| ∂μ
  by_contra! h
  let δ := (c - (K+1)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr h)
  have hprob := hw (fun t => |clip R t|) (clip_continuous R).abs
    ⟨R, fun t => by rw [abs_abs]; exact clip_bound hR t⟩ δ hδ
  obtain ⟨n, hn, ht, hw'⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (htail.and (hprob.eventually_lt_const hp))).exists
  have hu := (measure_union_le _ _).trans_lt (ENNReal.add_lt_add ht hw')
  rw [ENNReal.add_halves] at hu
  apply (not_le.mpr hu)
  rw [← measure_univ (μ := law d n)]
  apply measure_mono
  intro ω _
  change ENNReal.ofReal 1 < (∫⁻ t, logTail K t ∂ν z ω) ∨
    δ < |(∫ t, |clip R t| ∂ν z ω) - c|
  apply or_iff_not_imp_left.mpr
  intro hb
  have hm := sample_clip_bound hR hK hn ω (not_lt.mp hb)
  apply lt_abs.mpr
  right
  dsimp [δ] at hδ ⊢
  linarith only [hm, hδ]

private theorem clip_limit_abs (t : ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal |clip (k:ℝ) t|) atTop (𝓝 (absLog t)) := by
  by_cases ht : t = 0
  · simpa [ht, absLog, clip_zero] using ENNReal.tendsto_nat_nhds_top
  rw [absLog, if_neg ht]
  apply EventuallyEq.tendsto
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (clip_eventually ht)] with k hk
  simp [hk]

variable [IsProbabilityMeasure μ]

/-- The integral bound is for the genuine absolute logarithm, which is
infinite at zero, not Mathlib's total real-valued log. -/
theorem abs_log_finite (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z) :
    (∫⁻ t, absLog t ∂μ) < ∞ := by
  obtain ⟨B, hb⟩ := bounded_clips hd hw hsmall
  let f (k : ℕ) (t : ℝ) := ENNReal.ofReal |clip (k:ℝ) t|
  have hm (k : ℕ) : Measurable (f k) :=
    (clip_continuous k).abs.measurable.ennreal_ofReal
  have hbound (k : ℕ) : (∫⁻ t, f k t ∂μ) ≤ ENNReal.ofReal B := by
    have hi : Integrable (fun t => |clip (k:ℝ) t|) μ := by
      apply (integrable_const (k:ℝ)).mono' (clip_continuous k).abs.aestronglyMeasurable
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_abs]
      exact clip_bound (Nat.cast_nonneg _) _
    have h := ENNReal.ofReal_le_ofReal (hb (k:ℝ) (Nat.cast_nonneg _))
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t => abs_nonneg _)] at h
    exact h
  have he (t) : liminf (fun k => f k t) atTop = absLog t :=
    (clip_limit_abs t).liminf_eq
  have hfatou := lintegral_liminf_le (μ := μ) (u := atTop) hm
  simp_rw [he] at hfatou
  refine (hfatou.trans ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))
  exact (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall hbound))

theorem nonzero_ae (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z) :
    ∀ᵐ t ∂μ, t ≠ 0 := by
  have hm : Measurable absLog :=
    measurable_const.ite (measurableSet_singleton 0)
      (continuous_abs.measurable.comp Real.measurable_log).ennreal_ofReal
  filter_upwards [ae_lt_top hm (abs_log_finite hd hw hsmall).ne] with t ht
  intro h
  simp [absLog, h] at ht

theorem no_zero_atom (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z) :
    μ {0} = 0 := by
  have h := ae_iff.mp (nonzero_ae hd hw hsmall)
  simpa using h

theorem log_integrable (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z) :
    Integrable Real.log μ := by
  refine ⟨Real.measurable_log.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  apply lt_of_le_of_lt _ (abs_log_finite hd hw hsmall)
  apply lintegral_mono
  intro t
  by_cases ht : t = 0 <;> simp [absLog, ht, Real.enorm_eq_ofReal_abs]

theorem limit_clips (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z) :
    Tendsto (fun R => ∫ t, clip R t ∂μ) atTop (𝓝 (∫ t, Real.log t ∂μ)) := by
  have h0 := nonzero_ae hd hw hsmall
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖Real.log t‖)
    (Eventually.of_forall fun R => (clip_continuous R).aestronglyMeasurable) ?_
    (log_integrable hd hw hsmall).norm ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    filter_upwards [h0] with t ht
    simp only [Real.norm_eq_abs]
    exact (clip_properties hR ht).1
  · filter_upwards [h0] with t ht
    exact EventuallyEq.tendsto (clip_eventually ht)

private theorem sample_error (hR : 0 ≤ R) (ω : Ω n) :
    ENNReal.ofReal |(∫ t, Real.log t ∂ν z ω) - ∫ t, clip R t ∂ν z ω| ≤
      ∫⁻ t, logTail R t ∂ν z ω := by
  rw [← Real.enorm_eq_ofReal_abs,
    ← integral_sub (integrable_ν z ω _) (integrable_ν z ω _)]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (clip_tail hR))

/-- Convergence of the integrals of the total real logarithm. The exceptional
case t = 0 is accounted for separately in `singular_probability`. -/
theorem singular_log_limit (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      ε < |(∫ t, Real.log t ∂ν z ω) - ∫ t, Real.log t ∂μ|}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro a ha
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have hp := ENNReal.half_pos ha.ne'
  have hlim := Metric.tendsto_nhds.mp (limit_clips hd hw hsmall) δ hδ
  obtain ⟨R, hR, ht, hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tails_small hd hsmall hδ hp).and hlim)).exists
  rw [Real.dist_eq] at hl
  have hc := hw (clip R) (clip_continuous R) ⟨R, clip_bound hR⟩ δ hδ
  filter_upwards [ht, hc.eventually_lt_const hp] with n hnt hnc
  have hu := (measure_union_le _ _).trans_lt (ENNReal.add_lt_add hnt hnc)
  rw [ENNReal.add_halves] at hu
  apply le_trans _ hu.le
  apply measure_mono
  intro ω hω
  change ε < |(∫ t, Real.log t ∂ν z ω) - ∫ t, Real.log t ∂μ| at hω
  change ENNReal.ofReal δ < (∫⁻ t, logTail R t ∂ν z ω) ∨
    δ < |(∫ t, clip R t ∂ν z ω) - ∫ t, clip R t ∂μ|
  by_contra! hb
  have he := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    ((sample_error hR ω).trans hb.1)
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb.2
  obtain ⟨hl₁, hl₂⟩ := abs_lt.mp hl
  have heq : ε = δ+δ+δ := by unfold δ; ring
  rcases lt_abs.mp hω with h | h <;>
    linarith only [heq, he₁, he₂, hb₁, hb₂, hl₁, hl₂, h]

private theorem zero_forces_tail (hn : 0 < n) (ω : Ω n)
    (hdet : (shifted z ω).det = 0) (R : ℝ) :
    (∫⁻ t, logTail R t ∂ν z ω) = ∞ := by
  have he := (det_singular (shifted z ω)).symm
  rw [hdet, norm_zero, Finset.prod_eq_zero_iff] at he
  obtain ⟨i, hi, hi'⟩ := he
  rw [ν, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  have htop : (∑ j, logTail R (singular (shifted z ω) j)) = ∞ := by
    apply top_unique
    apply le_trans _ (Finset.single_le_sum (fun _ _ => zero_le) hi)
    simp [hi', logTail, absLog]
  rw [htop, smul_eq_mul, ENNReal.mul_top (by positivity)]

omit [IsProbabilityMeasure μ] in
/-- Singular matrices have vanishing probability at the chosen shift.
This needs the lower-tail input, but not weak convergence. -/
theorem singular_probability (hd : 0 ≤ d) (hsmall : SmallLog d z) :
    Tendsto (fun n => law d n {ω | (shifted z ω).det = 0}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro a ha
  obtain ⟨R, htail⟩ := (tails_small hd hsmall zero_lt_one ha).exists
  filter_upwards [eventually_gt_atTop (0:ℕ), htail] with n hn ht
  apply le_trans _ ht.le
  apply measure_mono
  intro ω hω
  change ENNReal.ofReal 1 < ∫⁻ t, logTail R t ∂ν z ω
  rw [zero_forces_tail hn ω hω]
  exact ENNReal.ofReal_lt_top

/-- At nonsingular shifts, the empirical eigenvalue potential and the
empirical singular-law log integral both equal the normalized log determinant. -/
theorem regular_identity (ω : Ω n) (hdet : (shifted z ω).det ≠ 0) :
    ModelEdge.average (fun w => Real.log ‖z-w‖) ω =
      Real.log ‖(shifted z ω).det‖ / n ∧
    Real.log ‖(shifted z ω).det‖ / n = ∫ t, Real.log t ∂ν z ω := by
  have hs := norm_ne_zero_iff.mpr hdet
  have he := hs
  rw [det_singular] at hs
  rw [shifted, shift_norm] at he
  constructor
  · rw [shifted, shift_norm, Real.log_prod (Finset.prod_ne_zero_iff.mp he)]
    rfl
  · rw [integral_ν, det_singular, Real.log_prod (Finset.prod_ne_zero_iff.mp hs)]

private theorem transfer_regular (hd : 0 ≤ d) (hw : WeakShift d z μ)
    (hsmall : SmallLog d z) (f : ∀ n, Ω n → ℝ)
    (hf : ∀ n (ω : Ω n), (shifted z ω).det ≠ 0 → f n ω = ∫ t, Real.log t ∂ν z ω)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      (shifted z ω).det = 0 ∨ ε < |f n ω - ∫ t, Real.log t ∂μ|}) atTop (𝓝 0) := by
  have h := (singular_probability hd hsmall).add (singular_log_limit hd hw hsmall ε hε)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards with n
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  change (shifted z ω).det = 0 ∨
    ε < |(∫ t, Real.log t ∂ν z ω) - ∫ t, Real.log t ∂μ|
  by_cases hdet : (shifted z ω).det = 0
  · exact Or.inl hdet
  · right
    rw [← hf n ω hdet]
    exact hω.resolve_left hdet

/-- The convergence assertion for the normalized log determinant.
Singular shifts count as failures regardless of the convention for log 0. -/
theorem log_det_limit (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω | (shifted z ω).det = 0 ∨
      ε < |Real.log ‖(shifted z ω).det‖ / n - ∫ t, Real.log t ∂μ|}) atTop (𝓝 0) :=
  transfer_regular hd hw hsmall (fun n ω => Real.log ‖(shifted z ω).det‖ / n)
    (fun _ ω hdet => (regular_identity ω hdet).2) ε hε

/-- The convergence assertion for the actual empirical log potential,
with all eigenvalues counted according to algebraic multiplicity.
If z is itself an eigenvalue the event includes the outcome automatically. -/
theorem potential_limit (hd : 0 ≤ d) (hw : WeakShift d z μ) (hsmall : SmallLog d z)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω | (shifted z ω).det = 0 ∨
      ε < |ModelEdge.average (fun w => Real.log ‖z-w‖) ω - ∫ t, Real.log t ∂μ|})
      atTop (𝓝 0) := by
  apply transfer_regular hd hw hsmall
    (fun _ ω => ModelEdge.average (fun w => Real.log ‖z-w‖) ω) _ ε hε
  intro n ω hdet
  obtain ⟨he, hs⟩ := regular_identity ω hdet
  exact he.trans hs

end
end SpectralEdge.LogLimit
