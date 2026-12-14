import Campbell
import Balance

/-!
## From the compound Poisson identity to ordinary edges

Condition first on the independent incoming sum V. Adding one mark y to
the outgoing sum changes the root message from x to x/(1+xy). Testing
against the identity and its restriction to [0,1] gives the two balance
formulas on the same product space.
-/

namespace SpectralEdge.CampbellPair
open MeasureTheory ProbabilityTheory Filter Cavity
noncomputable section
variable {d s η F : ℝ} {S : Moment.Samples d s η}

private theorem average_uv (S : Moment.Samples d s η)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ ω ω', ‖f (S.U ω, S.V ω')‖ ≤ 1) :
    (∫ ω, f (S.U ω, S.V ω) ∂S.P) =
      ∫ ω', ∫ ω, f (S.U ω, S.V ω') ∂S.P ∂S.P := by
  let g (z : S.Ω × S.Ω) := (S.U z.1, S.V z.2)
  have hm : Measurable g :=
    (S.measU.comp measurable_fst).prodMk (S.measV.comp measurable_snd)
  have he : IdentDistrib (fun ω => (S.U ω, S.V ω)) g S.P (S.P.prod S.P) := by
    refine ⟨(S.measU.prodMk S.measV).aemeasurable, hm.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map S.measU.aemeasurable
      S.measV.aemeasurable).mp S.independent,
      Measure.map_prod_map S.P S.P S.measU S.measV]
    rfl
  have hi : Integrable (f ∘ g) (S.P.prod S.P) :=
    (integrable_const (1:ℝ)).mono' (hf.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.1 z.2)
  exact (he.comp hf).integral_eq.trans (integral_prod_symm _ hi)

private theorem add_mark {u v y : ℝ} (hs : 0 < s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    message s (u+y) v = message s u v / (1 + message s u v * y) := by
  have h₁ : 0 < s + u*v := by positivity
  have h₂ : 0 < s + (u+y)*v := by positivity
  have h₃ : 0 < 1 + v/(s+u*v)*y := by positivity
  unfold message
  field_simp
  left
  ring

private theorem x_meas (S : Moment.Samples d s η) : Measurable S.X :=
  S.measV.div (measurable_const.add (S.measU.mul S.measV))

private theorem msg_meas (s : ℝ) :
    Measurable (fun z : ℝ × ℝ => message s z.1 z.2) :=
  measurable_snd.div (measurable_const.add (measurable_fst.mul measurable_snd))

private def weight (g : ℝ → ℝ) (x y : ℝ) := y * g (x / (1+x*y))

variable {g : ℝ → ℝ}

private theorem weight_meas {Ω : Type} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hg : Measurable g) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun z => weight g (X z) (Y z)) :=
  hy.mul (hg.comp (hx.div (measurable_const.add (hx.mul hy))))

private theorem weight_bound (hb : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ x)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖weight g x y‖ ≤ 1 := by
  have hd : 0 < 1 + x*y := by positivity
  obtain ⟨ha, hc⟩ := hb (x / (1+x*y)) (by positivity)
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy ha)]
  apply (mul_le_mul_of_nonneg_left hc hy).trans
  rw [← mul_div_assoc, div_le_one hd, mul_comm]
  exact le_add_of_nonneg_left zero_le_one

private def other (S : Moment.Samples d s η) (g : ℝ → ℝ) (x : ℝ) :=
  ∫ ω, weight g x (S.X ω) ∂S.P

private theorem other_meas (S : Moment.Samples d s η) (hg : Measurable g) :
    Measurable (other S g) := by
  have hm : Measurable (fun z : ℝ × S.Ω => weight g z.1 (S.X z.2)) :=
    weight_meas hg measurable_fst ((x_meas S).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := S.P)).measurable

private theorem other_bound (S : Moment.Samples d s η) (hs : 0 < s)
    (hb : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ x) {x : ℝ} (hx : 0 ≤ x) :
    ‖other S g x‖ ≤ 1 := by
  unfold other
  apply (norm_integral_le_of_norm_le_const (C := 1)
    (Eventually.of_forall fun ω => weight_bound hb hx (S.x_nonneg hs ω))).trans
  simp

private theorem as_pair (S : Moment.Samples d s η) (hs : 0 < s)
    (hg : Measurable g) (hb : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ x) :
    (∫ ω, other S g (S.X ω) ∂S.P) =
      ∫ z, weight g (S.X z.1) (S.X z.2) ∂S.P.prod S.P := by
  symm
  apply integral_prod
  have hm : Measurable (fun z : S.Ω × S.Ω => weight g (S.X z.1) (S.X z.2)) :=
    weight_meas hg ((x_meas S).comp measurable_fst) ((x_meas S).comp measurable_snd)
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => weight_bound hb (S.x_nonneg hs z.1) (S.x_nonneg hs z.2))

/-- Apply the scalar Campbell identity at each fixed value of V.
Taking the positive part of the argument extends the test to a bounded
function on the whole real line without changing either integral. -/
private theorem conditional (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η)
    (hg : Measurable g) (hb : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ x) {v : ℝ}
    (hv : 0 ≤ v) :
    (∫ ω, (S.U ω - η) * g (message s (S.U ω) v) ∂S.P) =
      d * ∫ ω, other S g (message s (S.U ω) v) ∂S.P := by
  let f (u : ℝ) := g (message s (max 0 u) v)
  have hf : Measurable f :=
    hg.comp (measurable_const.div
      (measurable_const.add ((measurable_const.max measurable_id).mul measurable_const)))
  have hf' (u : ℝ) : |f u| ≤ v / s := by
    have hn : 0 ≤ max 0 u := le_max_left _ _
    have ht : 0 ≤ message s (max 0 u) v := by unfold message; positivity
    obtain ⟨ha,hc⟩ := hb _ ht
    unfold f
    rw [abs_of_nonneg ha]
    exact hc.trans (div_le_div_of_nonneg_left hv hs
      (le_add_of_nonneg_right (mul_nonneg hn hv)))
  have hl (ω) : f (S.U ω) = g (message s (S.U ω) v) := by
    simp only [f, max_eq_right (S.nonnegU ω)]
  have hr (ω ω') : S.X ω' * f (S.U ω + S.X ω') =
      weight g (message s (S.U ω) v) (S.X ω') := by
    simp only [f, max_eq_right (add_nonneg (S.nonnegU ω) (S.x_nonneg hs ω')),
      add_mark hs (S.nonnegU ω) hv (S.x_nonneg hs ω'), weight]
  have he := Campbell.size_bias h hs hη f hf hf'
  simp_rw [hl, hr] at he
  exact he

private theorem pair (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η)
    (hg : Measurable g) (hb : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ x) :
    (∫ ω, (S.U ω - η) * g (S.X ω) ∂S.P) =
      d * ∫ z, weight g (S.X z.1) (S.X z.2) ∂S.P.prod S.P := by
  let m (z : ℝ × ℝ) := message s z.1 z.2
  let a (z : ℝ × ℝ) := (z.1-η) * g (m z)
  let b (z : ℝ × ℝ) := other S g (m z)
  have hm : Measurable m := msg_meas s
  have ha : Measurable a := (measurable_fst.sub measurable_const).mul (hg.comp hm)
  have hbm : Measurable b := (other_meas S hg).comp hm
  have hn (ω ω') : 0 ≤ m (S.U ω, S.V ω') := by
    exact div_nonneg (S.nonnegV ω') (add_nonneg hs.le
      (mul_nonneg (S.nonnegU ω) (S.nonnegV ω')))
  have hba (ω ω') : ‖a (S.U ω, S.V ω')‖ ≤ 1 := by
    obtain ⟨hp,hq⟩ := hb _ (hn ω ω')
    have hu := sub_nonneg.mpr (S.u_lower ω)
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu hp)]
    apply (mul_le_mul_of_nonneg_left hq hu).trans
    apply (mul_le_mul_of_nonneg_right (sub_le_self (S.U ω) hη.le) (hn ω ω')).trans
    have hd := add_pos_of_pos_of_nonneg hs (mul_nonneg (S.nonnegU ω) (S.nonnegV ω'))
    dsimp only [m, message]
    rw [← mul_div_assoc, div_le_one hd]
    exact le_add_of_nonneg_left hs.le
  have hbb (ω ω') : ‖b (S.U ω, S.V ω')‖ ≤ 1 := other_bound S hs hb (hn ω ω')
  rw [← as_pair S hs hg hb]
  change (∫ ω, a (S.U ω, S.V ω) ∂S.P) = d * ∫ ω, b (S.U ω, S.V ω) ∂S.P
  rw [average_uv S a ha hba, average_uv S b hbm hbb, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω' =>
    conditional h hs hη hg hb (S.nonnegV ω'))

private theorem weight_id (x y : ℝ) : y * (x / (1+x*y)) = Balance.W x y := by
  rw [← mul_div_assoc, mul_comm y x]
  rfl

/-- All ordinary edges. -/
theorem full (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η) :
    (∫ ω, (S.U ω - η) * S.X ω ∂S.P) =
      d * ∫ z, Balance.W (S.X z.1) (S.X z.2) ∂S.P.prod S.P := by
  have he := pair h hs hη (measurable_id (α := ℝ)) (fun _ hx => ⟨hx, le_rfl⟩)
  simpa only [weight, id_eq, weight_id] using he

/-- The same identity, retaining exactly those roots whose updated
message is at most one. -/
theorem small (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η) :
    (∫ ω, if S.X ω ≤ 1 then (S.U ω - η) * S.X ω else 0 ∂S.P) =
      d * ∫ z, if S.X z.1 / (1 + S.X z.1 * S.X z.2) ≤ 1 then
        Balance.W (S.X z.1) (S.X z.2) else 0 ∂S.P.prod S.P := by
  let f (x : ℝ) := if x ≤ 1 then x else 0
  have hm : Measurable f :=
    measurable_id.ite (measurableSet_le measurable_id measurable_const) measurable_const
  have hb (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x ∧ f x ≤ x := by
    unfold f
    split <;> simp [hx]
  simpa only [weight, f, mul_ite, mul_zero, weight_id] using pair h hs hη hm hb

/-- Combined finite-η inequality, with neither balance identity assumed. -/
theorem bound (h : PoissonRoot S F) (hd : 0 < d) (hs : 0 < s) (hη : 0 < η) :
    1 ≤ 2 * (S.P.real {ω | 1 < S.X ω} + η +
      s * (∫ ω, if 1 ≤ S.U ω then (S.U ω)⁻¹ else 0 ∂S.P) +
      d * (∫ ω, if S.X ω ≤ 1 then S.X ω else 0 ∂S.P)) +
      S.P.real {ω | S.U ω < 1} ^ 2 + d * S.P.real {ω | 1 < S.X ω} ^ 2 :=
  Balance.bound (h.law hs) hd hs hη S.u_lower (full h hs hη) (small h hs hη)

end
end SpectralEdge.CampbellPair
