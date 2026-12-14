module

public import EnvelopePoint

/-!
## From a bottom window to the lower logarithmic tail

A fixed-size window is a set of indices, so the argument works for
any enumeration of the singular values. Among sets of the same size,
the sum of minus logarithms is maximized by the smallest singular
values. The one excluded case, a zero singular value, is handled by
removing the countable set of shifts at which a finite matrix is singular.
-/

@[expose] public section

namespace SpectralEdge.Bottom
open MeasureTheory Filter Topology Finset Bernoulli ModelMoment Hermitization Truncation
open scoped ENNReal
noncomputable section

/-- Small windows of the bottom singular values, with the endpoint
included. No coupling between sizes is used here. -/
def window (z : ℂ) (P : ∀ n, Measure (Ω n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧ a ≤ b ∧
    Tendsto (fun n => P n {ω | ∃ I : Finset (Fin n), I.card = ⌊a*n⌋₊+1 ∧
      ε*n < ∑ i ∈ I, -Real.log (singular (shifted z ω) i)}) atTop (𝓝 0)

variable {n m : ℕ} {d T ε R a : ℝ} {z : ℂ}

/-- The price of adding one arbitrary singular value to a window.
No bound on an individual singular value is needed. -/
private theorem padding (hT : 0 < T) {s : ℝ} (hs : 0 < s) :
    0 ≤ -Real.log s + T + s^2/T := by
  have h := Real.log_le_self hs.le
  have hi : s ≤ T + s^2/T := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hT]
    nlinarith [sq_nonneg (s-T)]
  linarith

private theorem finite_window (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hT : 0 < T) (hm : m ≤ n) (hr : ε*n < (m:ℝ)*R)
    (h : ∀ I : Finset (Fin n), I.card = m → (∑ i ∈ I, -Real.log (s i)) ≤ ε*n) :
    (∑ i ∈ univ.filter (fun i => s i < Real.exp (-R)), -Real.log (s i)) ≤
      ε*n + m*T + (∑ i, (s i)^2)/T := by
  let S := univ.filter (fun i => s i < Real.exp (-R))
  have hc : S.card ≤ m := by
    by_contra! hbad
    obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq hbad.le
    have hl (i : Fin n) (hi : i ∈ I) : R ≤ -Real.log (s i) := by
      have hh := (Real.log_lt_iff_lt_exp (hs i)).mpr (mem_filter.mp (hI hi)).2
      linarith
    have hh := (sum_le_sum hl).trans (h I hcard)
    rw [sum_const,nsmul_eq_mul,hcard] at hh
    exact (not_lt_of_ge hh) hr
  obtain ⟨I,hsub,_,hi⟩ := exists_subsuperset_card_eq (subset_univ S) hc (by simpa using hm)
  calc
    _ ≤ ∑ i ∈ S, (-Real.log (s i) + T + s i ^ 2 / T) := by
      refine sum_le_sum fun i _ => ?_
      exact (le_add_of_nonneg_right hT.le).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ ∑ i ∈ I, (-Real.log (s i) + T + s i ^ 2 / T) :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => padding hT (hs i)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,hi,nsmul_eq_mul,← sum_div]
      exact add_le_add (add_le_add_left (h I hi) _) (div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) hT.le)

private theorem empirical_tail (ω : Ω n) (hd : (shifted z ω).det ≠ 0) (hr : 0 < R) :
    (∫⁻ t, smallLog R t ∂ν z ω) = ENNReal.ofReal
      ((∑ i ∈ univ.filter (fun i => singular (shifted z ω) i < Real.exp (-R)),
        -Real.log (singular (shifted z ω) i)) / n) := by
  have he := norm_ne_zero_iff.mpr hd
  rw [det_singular] at he
  have hp (i : Fin n) : 0 < singular (shifted z ω) i :=
    (singular_nonneg _ i).lt_of_ne (prod_ne_zero_iff.mp he i (mem_univ _)).symm
  have ht (i : Fin n) (hi : i ∈ univ.filter
      (fun i => singular (shifted z ω) i < Real.exp (-R))) :
      Real.log (singular (shifted z ω) i) ≤ 0 :=
    ((Real.log_lt_iff_lt_exp (hp i)).mpr (mem_filter.mp hi).2).le.trans (neg_nonpos.mpr hr.le)
  rw [ν, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  rw [smul_eq_mul,one_div,← inv_mul_eq_div,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun i hi => neg_nonneg.mpr (ht i hi)),sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold smallLog
  split
  · next hi =>
    rw [absLog,if_neg (hp i).ne',abs_of_nonpos (ht i (mem_filter.mpr ⟨mem_univ i,hi⟩))]
  · rfl

private theorem sized (hT : 0 < T) (ha : 0 < a)
    (hu : a ≤ min (1/2) (ε/(2*T))) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ⌊a*n⌋₊+1 ≤ n ∧ ((⌊a*n⌋₊+1 : ℕ):ℝ)*T ≤ ε*n := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/a))] with n hn hn'
  have hv : 1 ≤ a*n := by rwa [div_le_iff₀ ha,mul_comm] at hn'
  have hfloor := Nat.floor_le (show 0 ≤ a*n by positivity)
  have hs : ((⌊a*n⌋₊+1 : ℕ):ℝ) ≤ 2*a*n := by rw [Nat.cast_succ]; linarith
  refine ⟨hn, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (le_min_iff.mp hu).1 (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show ((⌊a*n⌋₊+1 : ℕ):ℝ) ≤ n by linarith)
  · have h := (le_div_iff₀ (by positivity : 0 < 2*T)).mp (le_min_iff.mp hu).2
    apply (mul_le_mul_of_nonneg_right hs hT.le).trans
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

private theorem empirical_bound (hT : 0 < T) (he : 0 < ε) (ha : 0 < a)
    (hR : ε/a < R) (hn : 0 < n) (hm : ⌊a*n⌋₊+1 ≤ n)
    (hu : ((⌊a*n⌋₊+1 : ℕ):ℝ)*T ≤ ε*n) (ω : Ω n) (hd : (shifted z ω).det ≠ 0)
    (h : ∀ I : Finset (Fin n), I.card = ⌊a*n⌋₊+1 →
      (∑ i ∈ I, -Real.log (singular (shifted z ω) i)) ≤ ε*n)
    (h2 : (∫ t, t^2 ∂ν z ω) ≤ ε*T) :
    (∫⁻ t, smallLog R t ∂ν z ω) ≤ ENNReal.ofReal (3*ε) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hr := (div_pos he ha).trans hR
  have hp := norm_ne_zero_iff.mpr hd
  rw [det_singular] at hp
  have hs (i : Fin n) : 0 < singular (shifted z ω) i :=
    (singular_nonneg _ i).lt_of_ne (prod_ne_zero_iff.mp hp i (mem_univ _)).symm
  have ht : ε*n < ((⌊a*n⌋₊+1 : ℕ):ℝ)*R := by
    rw [Nat.cast_succ]
    calc
      _ < R*a*n := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hR) hn'
      _ = (a*n)*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (a*n)).le hr.le
  rw [empirical_tail ω hd hr]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hn']
  apply (finite_window _ hs hT hm ht h).trans
  rw [integral_ν,div_le_iff₀ hn'] at h2
  have h3 : (∑ i, singular (shifted z ω) i ^ 2) / T ≤ ε*n :=
    (div_le_iff₀ hT).mpr (by rw [mul_right_comm]; exact h2)
  linarith

private theorem large_probability (hd : 0 ≤ d) (z : ℂ) (hT : 0 < T) (he : 0 < ε)
    (n : ℕ) : law d n {ω | ε*T ≤ ∫ t, t^2 ∂ν z ω} ≤
      ENNReal.ofReal (2*(d+‖z‖^2)/ε/T) := by
  have hp : 0 ≤ᵐ[law d n] (fun ω => ∫ t, t^2 ∂ν z ω) :=
    Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  have hh := (mul_meas_ge_le_integral_of_nonneg hp Integrable.of_finite (ε*T)).trans
    (second_moment_bound hd z n)
  have h : (law d n).real {ω | ε*T ≤ ∫ t, t^2 ∂ν z ω} ≤ 2*(d+‖z‖^2)/ε/T := by
    rw [div_div, le_div_iff₀ (mul_pos he hT), mul_comm]
    exact hh
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal h

theorem small_at (hd : 0 ≤ d) (hdet : ∀ (n : ℕ) (ω : Ω n), (shifted z ω).det ≠ 0)
    (hw : window z (law d)) : SmallLog d z := by
  intro δ hδ
  let ε := δ/3
  have he : 0 < ε := by unfold ε; positivity
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  have hp := ENNReal.half_pos hb.ne'
  have ht : Tendsto (fun T : ℝ => 2*(d+‖z‖^2)/ε/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  obtain ⟨T,hT,hbT⟩ := ((eventually_gt_atTop 0).and (ht'.eventually_lt_const hp)).exists
  obtain ⟨a,ha,hu,hp'⟩ := hw ε he (min (1/2) (ε/(2*T))) (by positivity)
  filter_upwards [eventually_gt_atTop (ε/a)] with R hR
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [sized hT ha hu, hp'.eventually_lt_const hp] with n hn hw'
  have h1 := (measure_union_le _ _).trans
    (add_le_add hw'.le ((large_probability hd z hT he n).trans hbT.le))
  rw [ENNReal.add_halves] at h1
  apply le_trans _ h1
  apply measure_mono
  intro ω hω
  change ENNReal.ofReal δ < (∫⁻ t, smallLog R t ∂ν z ω) at hω
  change (∃ I : Finset (Fin n), I.card = ⌊a*n⌋₊+1 ∧
    ε*n < ∑ i ∈ I, -Real.log (singular (shifted z ω) i)) ∨ ε*T ≤ ∫ t, t^2 ∂ν z ω
  by_contra! hbad
  have hh := empirical_bound hT he ha hR hn.1 hn.2.1 hn.2.2 ω (hdet n ω)
    hbad.1 hbad.2.le
  rw [show 3*ε = δ by unfold ε; ring] at hh
  exact (not_lt_of_ge hh) hω

/-- The window hypothesis suffices at Lebesgue-almost every shift. -/
theorem small {d : ℝ} (hd : 1 < d) :
    ∀ᵐ z : ℂ ∂volume, window z (Bernoulli.law d) → ModelMoment.SmallLog d z := by
  filter_upwards [Envelope.regular_ae] with z hz
  exact small_at (zero_lt_one.trans hd).le hz

end
end SpectralEdge.Bottom
