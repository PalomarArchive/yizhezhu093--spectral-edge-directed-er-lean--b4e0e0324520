module

public import EnvelopeLimit
public import CompactDisk

/-! ## Compactness and identification of a deterministic sequence of spectra

Replace only the largest eigenvalue by zero, so the resulting probability
measures live on a fixed disk. Bounded continuous tests do not see this
change in the limit. At a fixed logarithmic floor the omitted eigenvalue
is also negligible. We then apply Fatou's lemma to the clipping errors
to obtain a cluster point for the unbounded logarithm at a.e. shift.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open ModelEdge Bernoulli LogKernel MeasureTheory Filter Topology
open scoped ENNReal

variable {n : ℕ} {d R : ℝ} {z : ℂ} {μ : Measure ℂ} {s : ℕ → ℕ}

private def inside (ω : Ω n) (i : Fin n) : ℂ :=
  if i.val = 0 then 0 else eig ω i

private def empirical (ω : Ω n) : Measure ℂ :=
  if n = 0 then Measure.dirac 0 else
    ENNReal.ofReal (1 / (n:ℝ)) • ∑ i, Measure.dirac (inside ω i)

private theorem empirical_integral (hn : 0 < n) (ω : Ω n) (f : ℂ → ℝ) :
    (∫ z, f z ∂empirical ω) = (∑ i, f (inside ω i)) / n := by
  rw [empirical, if_neg hn.ne', integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div, inv_mul_eq_div]
  simp

private theorem empirical_prob (ω : Ω n) : IsProbabilityMeasure (empirical ω) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [empirical, if_pos hn]
    infer_instance
  have h : (empirical ω).real Set.univ = 1 := by
    simpa [div_self (by positivity : (n:ℝ) ≠ 0)] using empirical_integral hn ω (fun _ => 1)
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp h

private theorem empirical_support (ω : Ω n) (hω : radius ω 1 ≤ Real.sqrt d + 1) :
    ∀ᵐ z ∂empirical ω, ‖z‖ ≤ Real.sqrt d + 1 := by
  have h0 : ‖(0:ℂ)‖ ≤ Real.sqrt d + 1 := by rw [norm_zero]; positivity
  rw [empirical]
  split
  · simpa using h0
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : ‖inside ω i‖ ≤ Real.sqrt d + 1 := by
    unfold inside
    split
    · exact h0
    next h =>
      have hb := (radius_order ω (Nat.one_le_iff_ne_zero.mpr h) i.isLt).trans hω
      rwa [radius, dif_pos i.isLt] at hb
  simp [Measure.dirac_apply, hi]

private theorem empirical_error (hn : 0 < n) (ω : Ω n) (f : ℂ → ℝ)
    {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    |average f ω - ∫ z, f z ∂empirical ω| ≤ (C+C)/n := by
  let k : Fin n := ⟨0,hn⟩
  have hzero (i : Fin n) (_ : i ∈ Finset.univ) (hi : i ≠ k) :
      f (eig ω i) - f (inside ω i) = 0 := by
    have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp [inside, h]
  rw [empirical_integral hn, ModelEdge.average, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single k hzero (by simp), abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hf _) (hf _)))
    (Nat.cast_nonneg _)

private theorem empirical_limit (hs : StrictMono s) (x : ∀ n, Ω (s n))
    (f : ℂ → ℝ) {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    (hl : Tendsto (fun n => ∫ z, f z ∂empirical (x n)) atTop (𝓝 (∫ z, f z ∂μ))) :
    Tendsto (fun n => average f (x n)) atTop (𝓝 (∫ z, f z ∂μ)) := by
  have h : Tendsto (fun n => (C+C) / (s n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ)),
    h.eventually_lt_const (half_pos hε), Metric.tendsto_nhds.mp hl _ (half_pos hε)]
    with n hn hn' hn''
  rw [Real.dist_eq] at hn'' ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add
    ((empirical_error hn (x n) f hf).trans_lt hn') hn'').trans_eq (add_halves ε))

private theorem floored_limit [IsProbabilityMeasure μ] (hs : StrictMono s) (x : ∀ n, Ω (s n))
    (hx : ∀ n, radius (x n) 1 ≤ Real.sqrt d + 1) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ Real.sqrt d + 1)
    (hl : ∀ f : ℂ → ℝ, Continuous f →
      Tendsto (fun n => ∫ z, f z ∂empirical (x n)) atTop (𝓝 (∫ z, f z ∂μ)))
    (hR : ‖z‖ + (Real.sqrt d + 1) ≤ R) :
    Integrable (floored R z) μ ∧
    Tendsto (fun n => average (floored R z) (x n)) atTop (𝓝 (∫ w, floored R z w ∂μ)) := by
  have hn : 0 ≤ R := le_trans (by positivity) hR
  have he : bounded R z =ᵐ[μ] floored R z := by
    filter_upwards [hμ] with w h
    exact min_eq_right (((floor_bounds hn z w).2.trans (add_le_add le_rfl h)).trans hR)
  have hb := empirical_limit hs x _ (bounded_abs hn z) (hl _ (bounded_continuous R z))
  refine ⟨(bounded_int hn μ z).congr he, ?_⟩
  rw [← integral_congr_ae he]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.tendsto_atTop.eventually (upper_error hR (half_pos hε)),
    Metric.tendsto_nhds.mp hb _ (half_pos hε)] with n hn' hn''
  rw [Real.dist_eq] at hn'' ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (hn' _ (hx n)) hn'').trans_eq
    (add_halves ε))

/-- Combined clipping cost on a deterministic sequence of matrices. -/
private def error (μ : Measure ℂ) (x : ∀ n, Ω (s n)) (k n : ℕ) (z : ℂ) :=
  meanLoss k μ z + sampleLoss k z (x n)

private theorem small_errors (μ : Measure ℂ) [IsProbabilityMeasure μ] (x : ∀ n, Ω (s n)) :
    ∀ᵐ z ∂volume, liminf (fun k => liminf (fun n => error μ x k n z) atTop) atTop = 0 := by
  have hm (k n : ℕ) : Measurable (error μ x k n) := by
    refine (meanLoss_meas k μ).add ?_
    apply measurable_const.mul
    refine Finset.univ.measurable_sum (f := fun i z =>
      ENNReal.ofReal (loss k z (eig (x n) i))) fun i _ => ?_
    exact ((loss_meas k).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hb (k n : ℕ) : (∫⁻ z, error μ x k n z) ≤ cost k + cost k := by
    unfold error
    rw [lintegral_add_left (meanLoss_meas k μ)]
    exact add_le_add (meanLoss_bound k μ) (sampleLoss_bound k (x n))
  let g (k : ℕ) (z : ℂ) := liminf (fun n => error μ x k n z) atTop
  have hgm (k : ℕ) : Measurable (g k) := Measurable.liminf (hm k)
  have hgb (k : ℕ) : (∫⁻ z, g k z) ≤ cost k + cost k :=
    (lintegral_liminf_le (μ := volume) (hm k)).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (hb k))))
  have hc : Tendsto (fun k : ℕ => cost k + cost k) atTop (𝓝 0) := by
    have h := cost_tends_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.add h
  apply (lintegral_eq_zero_iff (Measurable.liminf hgm)).mp
  apply le_antisymm _ (zero_le)
  apply (lintegral_liminf_le hgm).trans
  rw [← hc.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hgb)

private theorem mean_comparison (hfloor : Integrable (floored R z) μ)
    (he : meanLoss R μ z < ∞) :
    ENNReal.ofReal |(∫ w, floored R z w ∂μ) - Hole.L μ z| ≤ meanLoss R μ z := by
  have hi : Integrable (fun w => floored R z w - kernel z w) μ := by
    refine ⟨?_, ?_⟩
    · have hm : Measurable (fun w => floored R z w - kernel z w) := by
        unfold floored kernel
        fun_prop
      exact hm.aestronglyMeasurable
    · unfold HasFiniteIntegral
      simp_rw [Real.enorm_eq_ofReal_abs]
      exact he
  have hkernel : Integrable (kernel z) μ := by
    simpa [Pi.sub_def] using hfloor.sub hi
  change ENNReal.ofReal |(∫ w, floored R z w ∂μ) - ∫ w, kernel z w ∂μ| ≤ _
  rw [← Real.enorm_eq_ofReal_abs, ← integral_sub hfloor hkernel]
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact le_rfl

/-- Every subsequence with the prescribed weak limit has the limiting
logarithmic potential as a cluster value, for a.e. shift. The further
subsequence may depend on the shift. -/
private theorem log_subseq [IsProbabilityMeasure μ] (hs : StrictMono s) (x : ∀ n, Ω (s n))
    (hx : ∀ n, radius (x n) 1 ≤ Real.sqrt d + 1) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ Real.sqrt d + 1)
    (hl : ∀ f : ℂ → ℝ, Continuous f →
      Tendsto (fun n => ∫ z, f z ∂empirical (x n)) atTop (𝓝 (∫ z, f z ∂μ))) :
    ∀ᵐ z ∂volume, ∃ t : ℕ → ℕ, StrictMono t ∧
      Tendsto (fun n => average (kernel z) (x (t n))) atTop (𝓝 (Hole.L μ z)) := by
  filter_upwards [small_errors μ x] with z hz
  suffices MapClusterPt (Hole.L μ z) atTop (fun n => average (kernel z) (x n)) from
    this.tendsto_subseq
  refine mapClusterPt_iff_frequently.mpr fun S hS => ?_
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hS
  have hδ : 0 < ε/4 := by positivity
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (‖z‖ + (Real.sqrt d + 1)))
  obtain ⟨k,hk',hkerr⟩ := (hk.and_frequently (frequently_lt_of_liminf_lt
    (by isBoundedDefault) (hz.trans_lt (ENNReal.ofReal_pos.mpr hδ)))).exists
  obtain ⟨hi,ht⟩ := floored_limit hs x hx hμ hl hk'
  refine ((Metric.tendsto_nhds.mp ht _ hδ).and_frequently
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hkerr)).mono ?_
  rintro n ⟨hn,herr⟩
  have hdet : meanLoss k μ z ≤ ENNReal.ofReal (ε/4) := le_self_add.trans herr.le
  have hemp : sampleLoss k z (x n) ≤ ENNReal.ofReal (ε/4) := le_add_self.trans herr.le
  have h₁ := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    ((mean_comparison hi (hdet.trans_lt ENNReal.ofReal_lt_top)).trans hdet)
  have h₂ := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    ((sampleLoss_majorant k z (x n)).trans hemp)
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  rw [Real.dist_eq] at hn
  constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂, abs_lt.mp hn]

/-- Identification up to an additive constant. Choose one shift where
the preceding lemma and the assumed difference limit both hold. Along
its subsequence the reference potential at `w` must converge. On this
same subsequence all the differences still converge a.e., so a second
application of the lemma identifies each limit with the potential of
the common weak limit. No exceptional set uniform in subsequences is
required. -/
theorem cluster {d : ℝ} {s : ℕ → ℕ} (hs : StrictMono s) (x : ∀ n, Ω (s n))
    (hx : ∀ n, radius (x n) 1 ≤ Real.sqrt d + 1) {g : ℂ → ℝ} (w : ℂ)
    (hg : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n => average (kernel z) (x n) -
      average (kernel w) (x n)) atTop (𝓝 (g z))) :
    ∃ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (t : ℕ → ℕ) (c : ℝ), StrictMono t ∧
      (∀ᵐ z ∂μ, ‖z‖ ≤ Real.sqrt d + 1) ∧ (∀ᵐ z : ℂ ∂volume, Hole.L μ z = g z + c) ∧
      ∀ f : ℂ → ℝ, Continuous f → (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
        Tendsto (fun n => average f (x (t n))) atTop (𝓝 (∫ z, f z ∂μ)) := by
  haveI : ∀ n, IsProbabilityMeasure (empirical (x n)) := fun n => empirical_prob (x n)
  obtain ⟨μ,hp,t,ht,hμ,hl⟩ := CompactDisk.extract (fun n => empirical (x n))
    (fun n => empirical_support _ (hx n))
  have hq := log_subseq (hs.comp ht) (fun n => x (t n)) (fun n => hx (t n)) hμ hl
  obtain ⟨v,hv,j,hj,hj'⟩ := (hg.and hq).exists
  let a := t ∘ j
  have ha : StrictMono a := ht.comp hj
  let c := Hole.L μ v - g v
  have hw : Tendsto (fun n => average (kernel w) (x (a n))) atTop (𝓝 c) := by
    apply (hj'.sub (hv.comp ha.tendsto_atTop)).congr'
    filter_upwards with n
    simp [a]
  refine ⟨μ,hp,t,c,ht,hμ,?_,?_⟩
  · have hq' := log_subseq (hs.comp ha) (fun n => x (a n)) (fun n => hx (a n)) hμ
      (fun f hf => (hl f hf).comp hj.tendsto_atTop)
    filter_upwards [hg,hq'] with z hz hz'
    obtain ⟨u,hu,hu'⟩ := hz'
    have hlim : Tendsto (fun n => average (kernel z) (x (a n))) atTop (𝓝 (g z+c)) := by
      apply ((hz.comp ha.tendsto_atTop).add hw).congr'
      filter_upwards with n
      simp
    exact tendsto_nhds_unique hu' (hlim.comp hu.tendsto_atTop)
  · intro f hf hb
    exact empirical_limit (hs.comp ht) (fun n => x (t n)) f (fun z =>
      (abs_of_nonneg (hb z).1).le.trans (hb z).2) (hl f hf)

end SpectralEdge.ESD
end
