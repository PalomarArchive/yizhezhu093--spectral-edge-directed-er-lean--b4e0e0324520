module

public import Bridge

/-!
## Escape estimate at positive regularization

Average over the two orientations of an edge. The contribution may be
charged twice only if both independent endpoints are in the exceptional set.
The same estimate applies to the pair edge and to ordinary edges.
-/

@[expose] public section

namespace SpectralEdge.Balance
open MeasureTheory ProbabilityTheory Cavity Filter
noncomputable section

variable {d s η F x y : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma unit_int {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable f P := by
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]
    exact (h ω).2

private lemma double_count {w g : Ω × Ω → ℝ} {h : Ω → ℝ} {A : Set Ω}
    (hA : MeasurableSet A) (hw : Integrable w (P.prod P))
    (hg : Integrable g (P.prod P)) (hh : Integrable h P)
    (hsym : ∀ z, w z.swap = w z) (hrange : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (hbound : ∀ z, g z ≤ h z.2 + A.indicator (fun _ => w z) z.2) :
    2 * (∫ z, g z ∂P.prod P) ≤ 2 * (∫ ω, h ω ∂P) +
      (∫ z, w z ∂P.prod P) + P.real A ^ 2 := by
  let b := A.indicator (fun _ => (1:ℝ))
  have hb : Integrable b P := (integrable_const _).indicator hA
  have hf : Integrable (fun z => h z.1) (P.prod P) := by
    simpa using hh.mul_prod (integrable_const (μ := P) (1:ℝ))
  have hs : Integrable (fun z => h z.2) (P.prod P) := by
    simpa using (integrable_const (μ := P) (1:ℝ)).mul_prod hh
  have cmp (z : Ω × Ω) : g z + g z.swap ≤
      h z.1 + h z.2 + w z + b z.1 * b z.2 := by
    have h₁ := hbound z
    have h₂ := hbound z.swap
    rw [hsym z] at h₂
    obtain ⟨hw₀, hw₁⟩ := hrange z
    by_cases hx : z.1 ∈ A <;> by_cases hy : z.2 ∈ A <;>
      simp [b, Set.indicator_apply, hx, hy] at h₁ h₂ ⊢ <;> linarith
  have hi := integral_mono (hg.add hg.swap)
    (((hf.add hs).add hw).add (hb.mul_prod hb)) cmp
  rw [integral_add' hg hg.swap, integral_add' ((hf.add hs).add hw) (hb.mul_prod hb),
    integral_add' (hf.add hs) hw, integral_add' hf hs, integral_fun_fst h,
    integral_fun_snd h, integral_prod_mul b b, probReal_univ, one_smul] at hi
  have he : (∫ z, (g ∘ Prod.swap) z ∂P.prod P) = ∫ z, g z ∂P.prod P :=
    integral_prod_swap g
  have he' : (∫ ω, b ω ∂P) = P.real A := by
    unfold b
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rw [he, he'] at hi
  rwa [two_mul, two_mul, sq]

/-- The weight of an ordinary edge with incoming messages x and y. -/
def W (x y : ℝ) := x*y/(1+x*y)

lemma W_bounds (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ W x y ∧ W x y ≤ 1 := by
  have h := mul_nonneg hx hy
  exact ⟨div_nonneg h (by positivity), (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left zero_le_one)⟩

lemma W_meas {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => W (X ω) (Y ω)) :=
  (hX.mul hY).div (measurable_const.add (hX.mul hY))

variable (L : Law d s η F)

/-- Ordinary-edge averaging. For y ≤ 1 and x/(1+xy) ≤ 1,
the edge weight equals y times a number at most one. -/
lemma ordinary (hs : 0 < s) :
    2 * (∫ z, if L.X z.1 / (1 + L.X z.1 * L.X z.2) ≤ 1 then
      W (L.X z.1) (L.X z.2) else 0 ∂L.P.prod L.P) ≤
    2 * (∫ ω, if L.X ω ≤ 1 then L.X ω else 0 ∂L.P) +
      (∫ z, W (L.X z.1) (L.X z.2) ∂L.P.prod L.P) +
      L.P.real {ω | 1 < L.X ω} ^ 2 := by
  let w (z : L.Ω × L.Ω) := W (L.X z.1) (L.X z.2)
  have hX : Measurable (fun z : L.Ω × L.Ω => L.X z.1) := L.X_meas.comp measurable_fst
  have hY : Measurable (fun z : L.Ω × L.Ω => L.X z.2) := L.X_meas.comp measurable_snd
  have hrange (z) : 0 ≤ w z ∧ w z ≤ 1 := W_bounds (L.X_nonneg hs _) (L.X_nonneg hs _)
  have hw : Integrable w (L.P.prod L.P) := unit_int (W_meas hX hY) hrange
  refine double_count (measurableSet_lt measurable_const L.X_meas) hw ?_ ?_ ?_ hrange ?_
  · exact hw.indicator (measurableSet_le
      (hX.div (measurable_const.add (hX.mul hY))) measurable_const)
  · apply unit_int (L.X_meas.ite (measurableSet_le L.X_meas measurable_const) measurable_const)
    intro ω
    split_ifs with h
    · exact ⟨L.X_nonneg hs _, h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro z
    simp [w, W, mul_comm]
  · intro z
    by_cases hy : 1 < L.X z.2
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, hy, if_true, not_le.mpr hy,
        if_false, zero_add]
      split_ifs
      · exact le_rfl
      · exact (hrange z).1
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, hy, if_false, le_of_not_gt hy,
        if_true, add_zero]
      split_ifs with hx
      · have h := mul_le_mul_of_nonneg_right hx (L.X_nonneg hs z.2)
        rw [div_mul_eq_mul_div, one_mul] at h
        exact h
      · exact L.X_nonneg hs z.2

/-- Replacing V by an independent copy of U. -/
lemma law_iid : IdentDistrib (fun ω => (L.U ω, L.V ω))
    (fun z => (L.U z.1, L.U z.2)) L.P (L.P.prod L.P) := by
  refine ⟨(L.measU.prodMk L.measV).aemeasurable,
    ((L.measU.comp measurable_fst).prodMk (L.measU.comp measurable_snd)).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map L.measU.aemeasurable
    L.measV.aemeasurable).mp L.independent, ← L.same.map_eq,
    Measure.map_prod_map L.P L.P L.measU L.measU]
  rfl

/-- The pair weight at two branch sums. -/
def p (s x y : ℝ) := s/(s+x*y)

lemma p_bounds (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ p s x y ∧ p s x y ≤ 1 := by
  have h := mul_nonneg hx hy
  exact ⟨div_nonneg hs.le (by positivity), (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right h)⟩

lemma p_meas {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => p s (X ω) (Y ω)) :=
  measurable_const.div (measurable_const.add (hX.mul hY))

lemma p_int (hs : 0 < s) : Integrable (fun ω => p s (L.U ω) (L.V ω)) L.P :=
  unit_int (p_meas L.measU L.measV) (fun ω => p_bounds hs (L.nonnegU ω) (L.nonnegV ω))

/-- Pair-edge averaging. When V ≥ 1 and X ≤ 1 we have p = s X/V ≤ s/V. -/
lemma pair (hs : 0 < s) :
    2 * (∫ ω, if L.X ω ≤ 1 then p s (L.U ω) (L.V ω) else 0 ∂L.P) ≤
    2 * (s * (∫ ω, if 1 ≤ L.U ω then (L.U ω)⁻¹ else 0 ∂L.P)) +
      (∫ ω, p s (L.U ω) (L.V ω) ∂L.P) +
      L.P.real {ω | L.U ω < 1} ^ 2 := by
  have hm : Measurable (fun z : ℝ × ℝ => message s z.1 z.2) :=
    measurable_snd.div (measurable_const.add (measurable_fst.mul measurable_snd))
  have hp : Measurable (fun z : ℝ × ℝ => p s z.1 z.2) := p_meas measurable_fst measurable_snd
  have hp' : Measurable (fun z : ℝ × ℝ =>
      if message s z.1 z.2 ≤ 1 then p s z.1 z.2 else 0) :=
    hp.ite (measurableSet_le hm measurable_const) measurable_const
  have he : (∫ ω, p s (L.U ω) (L.V ω) ∂L.P) =
      ∫ z, p s (L.U z.1) (L.U z.2) ∂L.P.prod L.P :=
    ((law_iid L).comp hp).integral_eq
  have he' : (∫ ω, if L.X ω ≤ 1 then p s (L.U ω) (L.V ω) else 0 ∂L.P) =
      ∫ z, if message s (L.U z.1) (L.U z.2) ≤ 1 then
        p s (L.U z.1) (L.U z.2) else 0 ∂L.P.prod L.P :=
    ((law_iid L).comp hp').integral_eq
  rw [he, he', ← integral_const_mul s]
  let w (z : L.Ω × L.Ω) := p s (L.U z.1) (L.U z.2)
  have hu : Measurable (fun z : L.Ω × L.Ω => L.U z.1) := L.measU.comp measurable_fst
  have hv : Measurable (fun z : L.Ω × L.Ω => L.U z.2) := L.measU.comp measurable_snd
  have hrange (z) : 0 ≤ w z ∧ w z ≤ 1 := p_bounds hs (L.nonnegU _) (L.nonnegU _)
  have hw : Integrable w (L.P.prod L.P) := unit_int (p_meas hu hv) hrange
  refine double_count (measurableSet_lt L.measU measurable_const) hw ?_ ?_ ?_ hrange ?_
  · exact hw.indicator (measurableSet_le
      (hv.div (measurable_const.add (hu.mul hv))) measurable_const)
  · apply Integrable.const_mul
    apply unit_int (L.measU.inv.ite (measurableSet_le measurable_const L.measU) measurable_const)
    intro ω
    split_ifs with h
    · exact ⟨inv_nonneg.mpr (L.nonnegU ω), inv_le_one_of_one_le₀ h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro z
    simp [w, p, mul_comm]
  · intro z
    by_cases hy : L.U z.2 < 1
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, hy, if_true, not_le.mpr hy,
        if_false, mul_zero, zero_add]
      split_ifs
      · exact le_rfl
      · exact (hrange z).1
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, hy, if_false, le_of_not_gt hy,
        if_true, add_zero]
      split_ifs with hx
      · have hy₀ : 0 < L.U z.2 := one_pos.trans_le (le_of_not_gt hy)
        have hx₀ := L.nonnegU z.1
        have hden : 0 < s + L.U z.1 * L.U z.2 := by positivity
        have h := (div_le_one hden).mp hx
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hs.le hy₀ h
      · exact mul_nonneg hs.le (inv_nonneg.mpr (L.nonnegU _))

/-- The ordinary share and the pair share sum to at most one. After
restricting to X ≤ 1, their sum is at least 1 - η on this event. -/
lemma root (hs : 0 < s) (hη : 0 < η) (hU : ∀ ω, η ≤ L.U ω) :
    (∫ ω, (L.U ω - η) * L.X ω ∂L.P) + (∫ ω, p s (L.U ω) (L.V ω) ∂L.P) ≤ 1 ∧
    1 ≤ L.P.real {ω | 1 < L.X ω} + η +
      (∫ ω, if L.X ω ≤ 1 then (L.U ω - η) * L.X ω else 0 ∂L.P) +
      (∫ ω, if L.X ω ≤ 1 then p s (L.U ω) (L.V ω) else 0 ∂L.P) := by
  let a ω := (L.U ω - η) * L.X ω
  let b ω := p s (L.U ω) (L.V ω)
  have he (ω) : a ω + b ω + η * L.X ω = 1 := by
    have hp := add_pos_of_pos_of_nonneg hs (mul_nonneg (L.nonnegU ω) (L.nonnegV ω))
    unfold a b p Law.X message
    field_simp
    ring
  have hb : Integrable b L.P := p_int L hs
  have ha : Integrable a L.P := by
    apply unit_int ((L.measU.sub measurable_const).mul L.X_meas)
    intro ω
    have hb₀ : 0 ≤ b ω := (p_bounds hs (L.nonnegU ω) (L.nonnegV ω)).1
    exact ⟨mul_nonneg (sub_nonneg.mpr (hU ω)) (L.X_nonneg hs ω),
      by
        change a ω ≤ 1
        linarith only [he ω, hb₀, mul_nonneg hη.le (L.X_nonneg hs ω)]⟩
  have hc : Integrable (fun _ : L.Ω => (1:ℝ)) L.P := integrable_const _
  constructor
  · have h : a + b ≤ fun _ => (1:ℝ) := by
      intro ω
      simp only [Pi.add_apply]
      linarith only [he ω, mul_nonneg hη.le (L.X_nonneg hs ω)]
    have hi := integral_mono (ha.add hb) hc h
    rw [integral_add' ha hb, integral_const, probReal_univ, one_smul] at hi
    exact hi
  · let A := {ω | 1 < L.X ω}
    let B := {ω | L.X ω ≤ 1}
    have hm : MeasurableSet A := measurableSet_lt measurable_const L.X_meas
    have hn : MeasurableSet B := measurableSet_le L.X_meas measurable_const
    have ht : Integrable (fun _ : L.Ω => η) L.P := integrable_const _
    have h : (fun _ => (1:ℝ)) ≤ A.indicator (fun _ => 1) + (fun _ => η) +
        B.indicator a + B.indicator b := by
      intro ω
      by_cases hx : 1 < L.X ω
      · simp [A, B, Set.indicator_apply, hx, not_le.mpr hx, hη.le]
      · simp only [A, B, Pi.add_apply, Set.indicator_apply, Set.mem_setOf_eq, hx, if_false,
          le_of_not_gt hx, if_true]
        linarith only [he ω, mul_le_of_le_one_right hη.le (le_of_not_gt hx)]
    have hi := integral_mono hc ((((hc.indicator hm).add ht).add
      (ha.indicator hn)).add (hb.indicator hn)) h
    rw [integral_add' (((hc.indicator hm).add ht).add (ha.indicator hn)) (hb.indicator hn),
      integral_add' ((hc.indicator hm).add ht) (ha.indicator hn),
      integral_add' (hc.indicator hm) ht, integral_indicator_const _ hm, smul_eq_mul,
      mul_one, integral_const, integral_const, probReal_univ, one_smul, one_smul] at hi
    exact hi

/-- Finite-η balance. The two Campbell equalities are for all ordinary
edges and for the same edges on the event X ≤ 1, respectively. -/
theorem bound (hd : 0 < d) (hs : 0 < s) (hη : 0 < η) (hU : ∀ ω, η ≤ L.U ω)
    (hfull : (∫ ω, (L.U ω - η) * L.X ω ∂L.P) =
      d * ∫ z, W (L.X z.1) (L.X z.2) ∂L.P.prod L.P)
    (hsmall : (∫ ω, if L.X ω ≤ 1 then (L.U ω - η) * L.X ω else 0 ∂L.P) =
      d * ∫ z, if L.X z.1 / (1 + L.X z.1 * L.X z.2) ≤ 1 then
        W (L.X z.1) (L.X z.2) else 0 ∂L.P.prod L.P) :
    1 ≤ 2 * (L.P.real {ω | 1 < L.X ω} + η +
      s * (∫ ω, if 1 ≤ L.U ω then (L.U ω)⁻¹ else 0 ∂L.P) +
      d * (∫ ω, if L.X ω ≤ 1 then L.X ω else 0 ∂L.P)) +
      L.P.real {ω | L.U ω < 1} ^ 2 + d * L.P.real {ω | 1 < L.X ω} ^ 2 := by
  obtain ⟨h₁, h₂⟩ := root L hs hη hU
  rw [hfull] at h₁
  rw [hsmall] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (ordinary L hs) hd.le
  linarith only [h₁, h₂, h₃, pair L hs]

end
end SpectralEdge.Balance
