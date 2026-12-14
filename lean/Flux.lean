module

public import Star
public import Bridge

/-! ## Exchange of endpoints for the signed first variation -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Star
open Real MeasureTheory ProbabilityTheory Transport
abbrev Two := ℝ × ℝ

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} 

theorem log_int {f g : Ω → ℝ} (hf : Measurable f) (hp : ∀ ω, 0 < f ω)
    (hi : Integrable f P) (hg : Integrable g P) (hb : ∀ ω, (f ω)⁻¹ ≤ g ω) :
    Integrable (fun ω => log (f ω)) P := by
  refine (hi.add hg).mono' hf.log.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_eq_abs, abs_le]
  have ha := Real.log_le_self (hp ω).le
  have hv := inv_pos.mpr (hp ω)
  have hl := Real.log_le_self hv.le
  rw [Real.log_inv] at hl
  change -(f ω + g ω) ≤ _ ∧ _ ≤ f ω + g ω
  constructor <;> linarith only [ha, hl, hb ω, hp ω, hv]

theorem msg_log_int [IsProbabilityMeasure P] {η r : ℝ} {U V : Ω → ℝ}
    (he : 0 < η) (hr : 0 < r) (hu : ∀ ω, η ≤ U ω) (hv : ∀ ω, η ≤ V ω)
    (mu : Measurable U) (mv : Measurable V) (hi : Integrable U P) :
    Integrable (fun ω => log (msg r (U ω) (V ω))) P := by
  have hU := fun ω => he.trans_le (hu ω)
  have hV := fun ω => he.trans_le (hv ω)
  have hm : Measurable (fun ω => msg r (U ω) (V ω)) :=
    mv.div (measurable_const.add (mu.mul mv))
  have hp := fun ω => msg_pos hr (hU ω) (hV ω)
  have hi' : Integrable (fun ω => msg r (U ω) (V ω)) P := by
    refine (integrable_const (μ := P) (η⁻¹)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hp ω), ← one_div, le_div_iff₀ he]
    exact (mul_le_mul_of_nonneg_left (hu ω) (hp ω).le).trans (msg_lt hr (hU ω) (hV ω)).le
  refine log_int hm hp hi' (hi.add (integrable_const (r^2/η))) fun ω => ?_
  have h : (msg r (U ω) (V ω))⁻¹ = U ω + r^2/V ω := by
    rw [msg, inv_div, add_div, mul_div_cancel_right₀ _ (hV ω).ne', add_comm]
  rw [h]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg r) he (hv ω))

theorem symmetric_zero {A B : Ω → Two} {j : Two → ℝ} {f : Two → Two → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hj : Measurable j)
    (hrev : IdentDistrib (fun ω => (A ω, B ω)) (fun ω => (B ω, A ω)) P P)
    (ha : Integrable (fun ω => log (j (A ω))) P)
    (hb : Integrable (fun ω => log (j (B ω))) P)
    (hm : Measurable (fun z : Two × Two => f z.1 z.2))
    (hs : ∀ x y, f x y = f y x)
    (hl : ∀ ω, |f (A ω) (B ω)| ≤ 1) :
    Integrable (fun ω => flow (j (A ω)) (j (B ω)) (f (A ω) (B ω))) P ∧
    (∫ ω, flow (j (A ω)) (j (B ω)) (f (A ω) (B ω)) ∂P) = 0 := by
  let φ (z : Two × Two) := flow (j z.1) (j z.2) (f z.1 z.2)
  have hφ : Measurable φ := (((hj.comp measurable_fst).log.sub
    (hj.comp measurable_snd).log).div_const 2).mul hm
  constructor
  · refine ((ha.sub hb).div_const 2).norm.mono'
      (hφ.comp (hA.prodMk hB)).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    unfold flow
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hl ω)
  · have he := (hrev.comp hφ).integral_eq
    change (∫ ω, φ (A ω, B ω) ∂P) = ∫ ω, φ (B ω, A ω) ∂P at he
    have hflip (ω) : φ (B ω, A ω) = -φ (A ω, B ω) := by
      simp only [φ, hs (B ω) (A ω), flow_flip (j (A ω)) (j (B ω))]
    simp_rw [hflip, integral_neg] at he
    change (∫ ω, φ (A ω, B ω) ∂P) = 0
    linarith
theorem iid_swap [IsProbabilityMeasure P] {A B : Ω → Two} (hA : Measurable A)
    (hB : Measurable B) (hi : IndepFun A B P) (he : IdentDistrib A B P P) :
    IdentDistrib (fun ω => (A ω, B ω)) (fun ω => (B ω, A ω)) P P := by
  refine ⟨(hA.prodMk hB).aemeasurable, (hB.prodMk hA).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hi,
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hA.aemeasurable).mp hi.symm,
    he.map_eq]

theorem prod_swap [IsProbabilityMeasure P] {A B : Ω → Two} (hA : Measurable A)
    (hB : Measurable B) (he : IdentDistrib A B P P) :
    IdentDistrib (fun z : Ω × Ω => (A z.1, B z.2)) (fun z : Ω × Ω => (B z.2, A z.1))
      (P.prod P) (P.prod P) := by
  have hm := hA.prodMap hB
  refine ⟨hm.aemeasurable, ((hB.prodMap hA).comp measurable_swap).aemeasurable, ?_⟩
  change (P.prod P).map (Prod.map A B) = (P.prod P).map (Prod.map B A ∘ Prod.swap)
  rw [← Measure.map_map (hB.prodMap hA) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map P P hA hB, ← Measure.map_prod_map P P hB hA, he.map_eq]

end SpectralEdge.Star
end
