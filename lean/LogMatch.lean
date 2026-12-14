module

public import LogUpper

/-!
# Identifying the limiting potential almost everywhere

Use Fatou twice, first over matrix size and then over integer clipping
levels. This avoids choosing a coupling of the finite matrix spaces or
an exceptional set depending on a random sample. The potential itself
is not assumed to be bounded, or even measurable as a function of the
shift in the external singular-law hypothesis.
-/

@[expose] public section

namespace SpectralEdge.LogKernel
open MeasureTheory Filter Bernoulli ModelEdge ModelMoment LogLimit
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ} {R d : ℝ} {z : ℂ} {μ : Measure ℂ}

/-- Empirical mean of absolute clipping errors, with multiplicity. -/
def sampleLoss (R : ℝ) (z : ℂ) (ω : Ω n) :=
  ENNReal.ofReal (1 / (n:ℝ)) * ∑ i : Fin n, ENNReal.ofReal (loss R z (eig ω i))

private theorem sampleLoss_meas (R : ℝ) (n : ℕ) :
    Measurable (fun p : ℂ × Ω n => sampleLoss R p.1 p.2) := by
  apply measurable_const.mul
  refine Finset.univ.measurable_sum (f := fun i (p : ℂ × Ω n) =>
    ENNReal.ofReal (loss R p.1 (eig p.2 i))) fun i _ => ?_
  have he : Measurable (fun p : ℂ × Ω n => eig p.2 i) :=
    (eig_measurable i).comp measurable_snd
  unfold loss floored kernel
  fun_prop

theorem sampleLoss_bound (R : ℝ) (ω : Ω n) :
    (∫⁻ z, sampleLoss R z ω) ≤ cost R := by
  let f (i : Fin n) (z : ℂ) := ENNReal.ofReal (loss R z (eig ω i))
  have hm (i : Fin n) (_ : i ∈ Finset.univ) : Measurable (f i) := by
    unfold f loss floored kernel
    fun_prop
  unfold sampleLoss
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hm]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) => loss_bound R (eig ω i))) (zero_le))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have he : ENNReal.ofReal (1 / (n:ℝ)) * (n:ℝ≥0∞) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    have h' : (n:ℝ) ≠ 0 := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ h', ENNReal.ofReal_one]
  exact (mul_le_mul_of_nonneg_right he (zero_le)).trans_eq (one_mul _)

theorem sampleLoss_majorant (R : ℝ) (z : ℂ) (ω : Ω n) :
    ENNReal.ofReal |average (floored R z) ω - average (kernel z) ω| ≤ sampleLoss R z ω := by
  rw [ModelEdge.average, ModelEdge.average, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), sampleLoss, one_div]
  apply mul_le_mul_of_nonneg_left _ (zero_le)
  apply (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact le_rfl

/-- Expected empirical error plus deterministic clipping error. -/
def joint (d R : ℝ) (μ : Measure ℂ) (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  meanLoss R μ z + ∫⁻ ω, sampleLoss R z ω ∂law d n

variable [IsProbabilityMeasure μ]

private theorem joint_meas (d R : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] (n : ℕ) :
    Measurable (joint d R μ n) :=
  (meanLoss_meas R μ).add (sampleLoss_meas R n).lintegral_prod_right'

theorem joint_bound (d R : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫⁻ z, joint d R μ n z) ≤ cost R + cost R := by
  unfold joint
  rw [lintegral_add_left (meanLoss_meas R μ),
    lintegral_lintegral_swap (sampleLoss_meas R n).aemeasurable]
  apply add_le_add (meanLoss_bound R μ)
  exact (lintegral_mono (μ := law d n) (sampleLoss_bound R)).trans (by simp)

/-- For almost every z the two errors can simultaneously be made small
at arbitrarily large truncation levels and arbitrarily large sizes. -/
theorem joint_vanishes (d : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂volume, liminf (fun k : ℕ => liminf (fun n => joint d k μ n z) atTop) atTop = 0 := by
  let g (k : ℕ) (z : ℂ) := liminf (fun n => joint d k μ n z) atTop
  have hm (k : ℕ) : Measurable (g k) := Measurable.liminf (joint_meas d k μ)
  have hb (k : ℕ) : (∫⁻ z, g k z) ≤ cost k + cost k :=
    (lintegral_liminf_le (μ := volume) (joint_meas d k μ)).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall (joint_bound d k μ))))
  have hc : Tendsto (fun k : ℕ => cost k + cost k) atTop (𝓝 0) := by
    have h := cost_tends_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.add h
  apply (lintegral_eq_zero_iff (Measurable.liminf hm)).mp
  apply le_antisymm _ (zero_le)
  apply (lintegral_liminf_le hm).trans
  rw [← hc.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hb)

omit [IsProbabilityMeasure μ] in
private theorem kernel_comparison (hfloor : Integrable (floored R z) μ)
    (he : meanLoss R μ z < ∞) :
    Integrable (kernel z) μ ∧
      ENNReal.ofReal |(∫ w, floored R z w ∂μ) - ∫ w, kernel z w ∂μ| ≤ meanLoss R μ z := by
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
  refine ⟨hkernel, ?_⟩
  rw [← Real.enorm_eq_ofReal_abs, ← integral_sub hfloor hkernel]
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact le_rfl

/-- Local logarithmic integrability against the limiting eigenvalue law
for almost every shift. This does not use any shifted singular law. -/
theorem kernel_integrable_ae (hw : Weak d μ) (hu : Upper d) :
    ∀ᵐ z ∂volume, Integrable (kernel z) μ := by
  have he : ∀ᵐ z ∂volume, ∀ k : ℕ, meanLoss k μ z < ∞ :=
    ae_all_iff.mpr fun k => meanLoss_finite k μ
  filter_upwards [he] with z hz
  obtain ⟨k, hk⟩ := exists_nat_gt (‖z‖ + (Real.sqrt d + 1))
  exact (kernel_comparison (floor_int hw hu hk.le).1 (hz k)).1

/-- Markov's inequality produces a single matrix satisfying both a
prescribed high-probability event and a small empirical clipping error. -/
private theorem good_sample {δ : ℝ} (hδ : 0 < δ) {bad : Set (Ω n)}
    (hbad : law d n bad < 1/2)
    (he : (∫⁻ ω, sampleLoss R z ω ∂law d n) < ENNReal.ofReal δ * (1/2)) :
    ∃ ω : Ω n, ω ∉ bad ∧ |average (floored R z) ω - average (kernel z) ω| ≤ δ := by
  let A := {ω : Ω n | ENNReal.ofReal δ ≤ sampleLoss R z ω}
  have hA : law d n A < 1/2 := by
    have h := (mul_meas_ge_le_lintegral (μ := law d n)
      (measurable_of_countable (sampleLoss R z)) (ENNReal.ofReal δ)).trans_lt he
    exact lt_of_not_ge (fun ha => not_le.mpr h (mul_le_mul_of_nonneg_left ha (zero_le)))
  have hu := (measure_union_le bad A).trans_lt (ENNReal.add_lt_add hbad hA)
  rw [ENNReal.add_halves] at hu
  have h : ¬ (Set.univ : Set (Ω n)) ⊆ bad ∪ A := by
    intro h
    exact not_le.mpr hu ((measure_univ (μ := law d n)).symm.le.trans (measure_mono h))
  obtain ⟨ω, _, hω⟩ := Set.not_subset.mp h
  have hh := not_or.mp hω
  refine ⟨ω, hh.1, (ENNReal.ofReal_le_ofReal_iff hδ.le).mp ?_⟩
  exact (sampleLoss_majorant R z ω).trans (not_le.mp hh.2).le

/-- Compare two deterministic limits using only the vanishing combined
error for the given shift. -/
theorem identify {σ : Measure ℝ} [IsProbabilityMeasure σ]
    (hd : 0 ≤ d) (hw : Weak d μ) (hu : Upper d)
    (hz : liminf (fun k : ℕ => liminf (fun n => joint d k μ n z) atTop) atTop = 0)
    (hs : WeakShift d z σ) (hl : SmallLog d z) :
    (∫ w, kernel z w ∂μ) = ∫ t, Real.log t ∂σ := by
  let L := ∫ w, kernel z w ∂μ
  let M := ∫ t, Real.log t ∂σ
  by_contra hne
  let δ := |L-M|/5
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  let a := ENNReal.ofReal δ * (1/2)
  have ha : 0 < a := ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.ofReal_pos.mpr hδ, ENNReal.half_pos one_ne_zero⟩
  have hle : a ≤ ENNReal.ofReal δ := by
    exact mul_le_of_le_one_right (zero_le) (le_self_add.trans_eq (ENNReal.add_halves _))
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (‖z‖ + (Real.sqrt d + 1)))
  obtain ⟨k,hk',hkerr⟩ := (hk.and_frequently (frequently_lt_of_liminf_lt
    (by isBoundedDefault) (hz.trans_lt ha))).exists
  have hprob := (floor_limit hw hu hk' hδ).add (potential_limit hd hs hl δ hδ)
  rw [add_zero] at hprob
  obtain ⟨n,hprob',herr⟩ := ((hprob.eventually_lt_const
    (ENNReal.half_pos one_ne_zero)).and_frequently
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hkerr)).exists
  have hdet : meanLoss k μ z ≤ ENNReal.ofReal δ := le_self_add.trans (herr.le.trans hle)
  have hc := (kernel_comparison (floor_int hw hu hk').1
    (hdet.trans_lt ENNReal.ofReal_lt_top)).2
  have h₁ := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp (hc.trans hdet)
  have hb := (measure_union_le _ _).trans_lt hprob'
  have hemp : (∫⁻ ω, sampleLoss k z ω ∂law d n) < a := le_add_self.trans_lt herr
  obtain ⟨ω,hgood,h₃⟩ := good_sample hδ hb hemp
  have hh := not_or.mp hgood
  have h₂ : |average (floored k z) ω - ∫ w, floored k z w ∂μ| ≤ δ :=
    not_lt.mp hh.1
  have h₄ : |average (kernel z) ω - M| ≤ δ := not_lt.mp (not_or.mp hh.2).2
  have hab : |L-M| ≤ δ+δ+(δ+δ) := by
    apply (abs_sub_le L (average (floored k z) ω) M).trans
    apply add_le_add
    · rw [abs_sub_comm]
      exact (abs_sub_le _ (∫ w, floored k z w ∂μ) _).trans (add_le_add h₂ h₁)
    · exact (abs_sub_le _ (average (kernel z) ω) _).trans (add_le_add h₃ h₄)
  unfold δ at hδ hab
  linarith only [hδ,hab]

/-- The null set of excluded shifts depends on the limiting eigenvalue
law and d alone, not on the family of singular laws. -/
theorem identify_ae (hd : 0 ≤ d) (hw : Weak d μ) (hu : Upper d) :
    ∀ᵐ z ∂volume, Integrable (kernel z) μ ∧
      ∀ σ : Measure ℝ, IsProbabilityMeasure σ → WeakShift d z σ → SmallLog d z →
        (∫ w, Real.log ‖z-w‖ ∂μ) = ∫ t, Real.log t ∂σ := by
  filter_upwards [kernel_integrable_ae hw hu, joint_vanishes d μ] with z hi hz
  exact ⟨hi, fun _ _ hs hl => identify hd hw hu hz hs hl⟩

end
end SpectralEdge.LogKernel
