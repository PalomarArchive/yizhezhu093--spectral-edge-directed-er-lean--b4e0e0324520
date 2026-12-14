module

public import LogKernel
public import Support

/-!
# Upper clipping and the one possible outlier

Weak convergence for bounded tests transfers to the logarithm floored at
−R, at every fixed R > ‖z‖ + √d + 1. The upper spectral tail leaves only
one possible outlier. The deterministic bound ‖λ‖ ≤ n makes its normalized
logarithmic contribution negligible.
-/

@[expose] public section

namespace SpectralEdge.LogKernel
open MeasureTheory Filter Metric Bernoulli ModelEdge Hermitization
open scoped Topology ENNReal
noncomputable section

variable {n : ℕ} {d R : ℝ} {z : ℂ} {μ : Measure ℂ}

theorem eig_bound (ω : Ω n) (i : Fin n) : ‖eig ω i‖ ≤ (n : ℝ) := by
  obtain ⟨v, hv, he⟩ := eigenvector (matrix ω) i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    ⟨j, Finset.mem_univ _⟩
  have hp : 0 < ‖v k‖ := (norm_pos_iff.mpr (show v j ≠ 0 from hj)).trans_le
    (hk j (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_mul]
  have he' : ∑ l, matrix ω k l * v l = eig ω i * v k := congrFun he k
  rw [← he']
  apply (norm_sum_le _ _).trans
  have h (l : Fin n) (hl : l ∈ Finset.univ) :
      ‖matrix ω k l * v l‖ ≤ ‖v k‖ := by
    rw [norm_mul, matrix]
    split
    · simpa using hk l hl
    · simp
  simpa using Finset.sum_le_card_nsmul _ _ _ h

def bounded (R : ℝ) (z w : ℂ) := min R (floored R z w)

theorem floor_bounds (hR : 0 ≤ R) (z w : ℂ) :
    -R ≤ floored R z w ∧ floored R z w ≤ ‖z‖ + ‖w‖ := by
  have hp : 0 < max (Real.exp (-R)) ‖z-w‖ :=
    (Real.exp_pos _).trans_le (le_max_left _ _)
  refine ⟨(Real.le_log_iff_exp_le hp).mpr (le_max_left _ _), ?_⟩
  apply (Real.log_le_sub_one_of_pos hp).trans
  rw [sub_le_iff_le_add]
  exact max_le ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR)).trans
    (le_add_of_nonneg_left (by positivity)))
    ((norm_sub_le z w).trans (le_add_of_nonneg_right zero_le_one))

theorem bounded_continuous (R : ℝ) (z : ℂ) : Continuous (bounded R z) := by
  apply Continuous.min continuous_const
  apply Continuous.log
  · fun_prop
  · intro w
    exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'

theorem bounded_abs (hR : 0 ≤ R) (z w : ℂ) : |bounded R z w| ≤ R :=
  abs_le.mpr ⟨le_min (by linarith) (floor_bounds hR z w).1, min_le_left _ _⟩

private theorem log_sublinear (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (1+‖z‖+n) ≤ ε * n := by
  let a := ε/2
  have ha : 0 < a := half_pos hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((a * (1+‖z‖) - Real.log a) / a))] with n hn
  have hb := (div_le_iff₀ ha).mp hn
  have hp : 0 < 1+‖z‖+(n:ℝ) := by positivity
  have he := Real.log_le_sub_one_of_pos (mul_pos ha hp)
  rw [Real.log_mul ha.ne' hp.ne'] at he
  dsimp [a] at hb he
  linarith

/-- Deterministic upper-clipping estimate on the second-eigenvalue event. -/
theorem upper_error (hR : ‖z‖ + (Real.sqrt d + 1) ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ω : Ω n, radius ω 1 ≤ Real.sqrt d + 1 →
      |average (floored R z) ω - average (bounded R z) ω| ≤ ε := by
  have hR' : 0 ≤ R := le_trans (by positivity) hR
  filter_upwards [eventually_gt_atTop (0:ℕ), log_sublinear z hε] with n hn hlog
  intro ω hω
  let k : Fin n := ⟨0,hn⟩
  let g (i : Fin n) := floored R z (eig ω i) - bounded R z (eig ω i)
  have hzero (i : Fin n) (_ : i ∈ Finset.univ) (hi : i ≠ k) : g i = 0 := by
    have hi' : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun h => hi (Fin.ext h))
    have hb := (radius_order ω hi' i.isLt).trans hω
    rw [radius, dif_pos i.isLt] at hb
    have hle := ((floor_bounds hR' z (eig ω i)).2.trans
      (add_le_add le_rfl hb)).trans hR
    exact sub_eq_zero.mpr (min_eq_right hle).symm
  have htop : floored R z (eig ω k) ≤ Real.log (1+‖z‖+n) := by
    apply Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _))
    apply max_le
    · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR')).trans (by
        linarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) n])
    · exact (norm_sub_le _ _).trans (by linarith [eig_bound ω k])
  have hk : |g k| ≤ ε * n := by
    unfold g bounded
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    rcases le_total R (floored R z (eig ω k)) with h | h
    · rw [min_eq_left h]
      exact (sub_le_self _ hR').trans (htop.trans hlog)
    · rw [min_eq_right h, sub_self]
      positivity
  rw [ModelEdge.average, ModelEdge.average, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  change |∑ i, g i| ≤ _
  rw [Finset.sum_eq_single k hzero (by simp)]
  exact hk

variable [IsProbabilityMeasure μ]

theorem support_bound (hw : Weak d μ) (hu : Upper d) :
    ∀ᵐ w ∂μ, ‖w‖ ≤ Real.sqrt d + 1 := by
  let A (k : ℕ) := closedBall (0:ℂ) k \ ball (0:ℂ) (Real.sqrt d + 1)
  have hnull (k : ℕ) : μ (A k) = 0 := by
    by_contra h
    obtain ⟨x, hx, hs⟩ := Radial.compact_has_support
      ((isCompact_closedBall _ _).diff isOpen_ball) h
    exact hx.2 (mem_ball.mpr (by
      rw [dist_zero_right]
      exact (outer hw hu x hs).trans_lt (lt_add_one _)))
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hnull)
  intro w hw'
  obtain ⟨k, hk⟩ := exists_nat_gt ‖w‖
  exact Set.mem_iUnion.mpr ⟨k, mem_closedBall.mpr (by simpa using hk.le),
    fun h => hw' (by simpa using (mem_ball.mp h).le)⟩

theorem bounded_int (hR : 0 ≤ R) (μ : Measure ℂ) [IsProbabilityMeasure μ] (z : ℂ) :
    Integrable (bounded R z) μ := by
  apply (integrable_const R).mono' (bounded_continuous R z).aestronglyMeasurable
  exact Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact bounded_abs hR z w

theorem floor_int (hw : Weak d μ) (hu : Upper d) (hR : ‖z‖ + (Real.sqrt d + 1) ≤ R) :
    Integrable (floored R z) μ ∧
      (∫ w, bounded R z w ∂μ) = ∫ w, floored R z w ∂μ := by
  have hn : 0 ≤ R := le_trans (by positivity) hR
  have he : bounded R z =ᵐ[μ] floored R z := by
    filter_upwards [support_bound hw hu] with w h
    exact min_eq_right (((floor_bounds hn z w).2.trans (add_le_add le_rfl h)).trans hR)
  exact ⟨(bounded_int hn μ z).congr he, integral_congr_ae he⟩

theorem bounded_limit (hw : Weak d μ) (hR : 0 < R) (z : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      ε < |average (bounded R z) ω - ∫ w, bounded R z w ∂μ|}) atTop (𝓝 0) := by
  let f (w : ℂ) := (bounded R z w + R) / (2*R)
  have hf : Continuous f := ((bounded_continuous R z).add continuous_const).div_const _
  have h2 : 0 < 2*R := by positivity
  have hb (w : ℂ) : 0 ≤ f w ∧ f w ≤ 1 := by
    obtain ⟨ha, hc⟩ := abs_le.mp (bounded_abs hR.le z w)
    exact ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).mpr (by linarith)⟩
  have he : (∫ w, f w ∂μ) = ((∫ w, bounded R z w ∂μ) + R) / (2*R) := by
    unfold f
    rw [integral_div, integral_add (bounded_int hR.le μ z) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have he' {n : ℕ} (hn : 0 < n) (ω : Ω n) :
      average f ω = (average (bounded R z) ω + R) / (2*R) := by
    unfold ModelEdge.average f
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hp : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hlim := hw f hf hb (ε/(2*R)) (div_pos hε h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply measure_mono
  intro ω h
  change ε/(2*R) < |average f ω - ∫ w, f w ∂μ|
  rw [he, he' hn ω, ← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos h2]
  exact div_lt_div_of_pos_right h h2

theorem floor_limit (hw : Weak d μ) (hu : Upper d) (hR : ‖z‖ + (Real.sqrt d + 1) ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      ε < |average (floored R z) ω - ∫ w, floored R z w ∂μ|}) atTop (𝓝 0) := by
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hlim := (hu 1 zero_lt_one).add (bounded_limit hw hp z (half_pos hε))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [upper_error hR (half_pos hε)] with n hn
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  change Real.sqrt d + 1 < radius ω 1 ∨
      ε/2 < |average (bounded R z) ω - ∫ w, bounded R z w ∂μ|
  rw [(floor_int hw hu hR).2]
  by_contra! h
  apply not_le.mpr (show ε < |average (floored R z) ω - ∫ w, floored R z w ∂μ| from hω)
  apply (abs_sub_le _ (average (bounded R z) ω) _).trans
  exact (add_le_add (hn ω h.1) h.2).trans_eq (add_halves ε)

end
end SpectralEdge.LogKernel
