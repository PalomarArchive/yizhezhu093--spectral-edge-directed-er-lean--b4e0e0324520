module

public import LogUpper

/-! # The bounded continuous test functions of Section 7

The compactness argument uses [0,1]-valued real functions. Here we
make the change of normalization and the passage to complex tests explicit. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.ModelEdge
open MeasureTheory Filter Topology Bernoulli
variable {d : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem real_tests (hw : Weak d μ) {R : ℝ} (hR : 0 < R) (g : ℂ → ℝ)
    (hg : Continuous g) (hg' : ∀ z, |g z| ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω |
      ε < |average g ω - ∫ w, g w ∂μ|}) atTop (𝓝 0) := by
  have hgi : Integrable g μ := (integrable_const R).mono' hg.aestronglyMeasurable
    (Eventually.of_forall (fun w => by rw [Real.norm_eq_abs]; exact hg' w))
  let f (w : ℂ) := (g w + R) / (2*R)
  have hf : Continuous f := (hg.add continuous_const).div_const _
  have h2 : 0 < 2*R := by positivity
  have hb (w : ℂ) : 0 ≤ f w ∧ f w ≤ 1 := by
    obtain ⟨ha, hc⟩ := abs_le.mp (hg' w)
    exact ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).mpr (by linarith)⟩
  have he : (∫ w, f w ∂μ) = ((∫ w, g w ∂μ) + R) / (2*R) := by
    unfold f
    rw [integral_div, integral_add hgi (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have he' {n : ℕ} (hn : 0 < n) (ω : Ω n) :
      average f ω = (average g ω + R) / (2*R) := by
    unfold average f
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

def StrongTests (d : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ f : ℂ → ℂ, Continuous f → (∃ C : ℝ, ∀ w, ‖f w‖ ≤ C) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω |
      ε < ‖(∑ i, f (eig ω i)) / (n : ℂ) - ∫ z, f z ∂μ‖}) atTop (𝓝 0)

theorem complex_tests (hw : Weak d μ) : StrongTests d μ := by
  rintro f hf ⟨C,hC⟩ ε hε
  have hfi : Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall hC)
  have hc : 0 < C+1 := by linarith [norm_nonneg (f 0),hC 0]
  have h := real_tests hw hc (fun z => (f z).re) (Complex.continuous_re.comp hf)
    (fun z => (Complex.abs_re_le_norm _).trans (by linarith [hC z])) (half_pos hε)
  have g := real_tests hw hc (fun z => (f z).im) (Complex.continuous_im.comp hf)
    (fun z => (Complex.abs_im_le_norm _).trans (by linarith [hC z])) (half_pos hε)
  have ht := h.add g
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) ?_
  intro n
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  change ε < ‖(∑ i, f (eig ω i)) / (n : ℂ) - ∫ z, f z ∂μ‖ at hω
  have hm := lt_of_lt_of_le hω (Complex.norm_le_abs_re_add_abs_im _)
  have hr : (∫ z, (f z).re ∂μ) = (∫ z, f z ∂μ).re := integral_re hfi
  have hi : (∫ z, (f z).im ∂μ) = (∫ z, f z ∂μ).im := integral_im hfi
  simp only [Complex.sub_re,Complex.div_natCast_re,Complex.re_sum,Complex.sub_im,
    Complex.div_natCast_im,Complex.im_sum,← hr,← hi] at hm
  simp only [Set.mem_union,Set.mem_setOf_eq,average]
  exact or_iff_not_imp_left.mpr fun hx => by linarith

end SpectralEdge.ModelEdge
end
