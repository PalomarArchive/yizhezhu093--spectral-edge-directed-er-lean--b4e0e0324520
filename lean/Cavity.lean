module

public import Mathlib.Tactic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace SpectralEdge.Cavity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

/-!
Sections 4 and 5.  Here s = r².  The function cap t x is the paper's
ψ_t(x) = 1 - exp(-t x) in (4.5).  The Poisson product
calculation then becomes a single Laplace transform.  This gives a
quantitative bound on the radial deficit and on a message tail.

The input is a law at one fixed regularization parameter.  Neither the
existence of this law from the tree operator nor its identification with
the regularized Brown measure is postulated as a theorem.
-/

/-- The scalar cavity recursion. -/
def message (s U V : ℝ) : ℝ := V / (s + U * V)

/-- 1 minus the weight of the pair edge. -/
def deficit (s U V : ℝ) : ℝ := U * V / (s + U * V)

def cap (t x : ℝ) : ℝ := 1 - Real.exp (-(t * x))

/-- Independent nonnegative sums of the same law, the Laplace-transform
form of the compound Poisson recursion, and the radial identity. -/
structure Law (d s η F : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [probability : IsProbabilityMeasure P]
  U : Ω → ℝ
  V : Ω → ℝ
  measU : Measurable U
  measV : Measurable V
  nonnegU : ∀ ω, 0 ≤ U ω
  nonnegV : ∀ ω, 0 ≤ V ω
  independent : IndepFun U V P
  same : IdentDistrib U V P P
  laplace : ∀ t : ℝ, 0 < t →
    (∫ ω, cap t (V ω) ∂P) =
      1 - Real.exp (-(t * η + d * ∫ ω, cap t (message s (U ω) (V ω)) ∂P))
  radial : 1 - F = ∫ ω, deficit s (U ω) (V ω) ∂P

attribute [instance] Law.space Law.probability

variable {d s η F t α U V x : ℝ}

lemma cap_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ cap t x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hx)))

lemma cap_pos (ht : 0 < t) (hx : 0 < x) : 0 < cap t x :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht hx)))

lemma cap_le_one (t x : ℝ) : cap t x ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

lemma cap_le_linear (t x : ℝ) : cap t x ≤ t * x := by
  unfold cap
  linarith [Real.add_one_le_exp (-(t * x))]

lemma cap_mono (ht : 0 < t) : Monotone (cap t) := by
  intro x y hxy
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy ht.le))) _

lemma cap_meas (t : ℝ) : Measurable (cap t) :=
  measurable_const.sub ((measurable_const.mul measurable_id).neg.exp)

lemma cap_scale (ha : 0 < α) (ha1 : α ≤ 1) (t x : ℝ) :
    α * cap t x ≤ cap t (α * x) := by
  have hc := convexOn_exp.2 (Set.mem_univ (-(t*x))) (Set.mem_univ (0 : ℝ))
    ha.le (sub_nonneg.mpr ha1) (show α + (1 - α) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  unfold cap
  rw [show -(t * (α * x)) = α * (-(t*x)) by ring]
  linarith

lemma cap_one (ha1 : α < 1) : α ≤ cap (1 / (1 - α)) 1 := by
  have hb : 0 < 1 - α := sub_pos.mpr ha1
  unfold cap
  rw [mul_one, Real.exp_neg]
  have he : (Real.exp (1 / (1 - α)))⁻¹ ≤ 1 - α := by
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / (1 - α))) hb.le
    rw [add_mul, div_mul_cancel₀ _ hb.ne'] at h
    linarith
  linarith

/-- The hard cap lower bound in the paper. -/
theorem capped_message (hs : 0 < s) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hg : U ≤ 1 - α * s) :
    min 1 (α * V) ≤ message s U V := by
  have hp : 0 < s + U * V := by positivity
  apply (le_div_iff₀ hp).mpr
  rcases le_total 1 (α * V) with h | h
  · rw [min_eq_left h, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hg hv, mul_le_mul_of_nonneg_left h hs.le]
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hu hv),
      mul_le_mul_of_nonneg_right hg hv]

/-- Replace the good-event indicator by a lower bound
`1 - cap t U / cap t (1 - α*s)`; we clear the denominator. -/
lemma cap_comparison (hs : 0 < s) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : 0 < α) (ha1 : α < 1) (hc : 0 < 1 - α * s)
    (ht : 0 < t) (ht1 : α ≤ cap t 1) :
    (α * cap t (1 - α * s)) * cap t V - α * (cap t U * cap t V)
      ≤ cap t (1 - α * s) * cap t (message s U V) := by
  have hb := cap_pos ht hc
  have hv' := cap_nonneg ht hv
  rcases le_total U (1 - α * s) with h | h
  · have hlow : α * cap t V ≤ cap t (message s U V) := by
      refine le_trans ?_ (cap_mono ht (capped_message hs hu hv h))
      rcases le_total 1 (α * V) with hV | hV
      · rw [min_eq_left hV]
        exact (mul_le_of_le_one_right ha.le (cap_le_one _ _)).trans ht1
      · rw [min_eq_right hV]
        exact cap_scale ha ha1.le _ _
    have hterm := mul_nonneg ha.le (mul_nonneg (cap_nonneg ht hu) hv')
    linarith [mul_le_mul_of_nonneg_left hlow hb.le]
  · have hX : 0 ≤ message s U V := by unfold message; positivity
    have hpos := mul_nonneg hb.le (cap_nonneg ht hX)
    have hl := mul_le_mul_of_nonneg_right (cap_mono ht h) (mul_nonneg ha.le hv')
    linarith

lemma cap_deficit (hs : 0 < s) (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 < t) :
    cap t U * cap t V ≤ (s*t^2 + 1) * deficit s U V := by
  have h1 := mul_le_mul (cap_le_linear t U) (cap_le_linear t V) (cap_nonneg ht hv)
    (mul_nonneg ht.le hu)
  have h2 := mul_le_mul (cap_le_one t U) (cap_le_one t V) (cap_nonneg ht hv) zero_le_one
  unfold deficit
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < s + U * V)).mpr
  linarith [mul_le_mul_of_nonneg_left h1 hs.le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hu hv)]

/-- A bounded, measurable function on a probability space is integrable. -/
private lemma integrable_unit {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hm : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) : Integrable f P := by
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h1 ω

namespace Law

variable (L : Law d s η F)

def X (ω : L.Ω) := message s (L.U ω) (L.V ω)

def u (t : ℝ) := ∫ ω, cap t (L.X ω) ∂L.P

def y (t : ℝ) := ∫ ω, cap t (L.V ω) ∂L.P

lemma X_meas : Measurable L.X :=
  L.measV.div (measurable_const.add (L.measU.mul L.measV))

lemma X_nonneg (hs : 0 < s) (ω : L.Ω) : 0 ≤ L.X ω :=
  div_nonneg (L.nonnegV ω) (add_nonneg hs.le (mul_nonneg (L.nonnegU ω) (L.nonnegV ω)))

lemma intX (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun ω => cap t (L.X ω)) L.P :=
  integrable_unit ((cap_meas _).comp L.X_meas)
    (fun ω => cap_nonneg ht (L.X_nonneg hs ω)) (fun _ => cap_le_one _ _)

lemma intU (ht : 0 < t) : Integrable (fun ω => cap t (L.U ω)) L.P :=
  integrable_unit ((cap_meas _).comp L.measU)
    (fun ω => cap_nonneg ht (L.nonnegU ω)) (fun _ => cap_le_one _ _)

lemma intV (ht : 0 < t) : Integrable (fun ω => cap t (L.V ω)) L.P :=
  integrable_unit ((cap_meas _).comp L.measV)
    (fun ω => cap_nonneg ht (L.nonnegV ω)) (fun _ => cap_le_one _ _)

lemma intUV (ht : 0 < t) :
    Integrable (fun ω => cap t (L.U ω) * cap t (L.V ω)) L.P := by
  apply integrable_unit (((cap_meas _).comp L.measU).mul ((cap_meas _).comp L.measV))
  · exact fun ω => mul_nonneg (cap_nonneg ht (L.nonnegU ω)) (cap_nonneg ht (L.nonnegV ω))
  · exact fun ω => mul_le_one₀ (cap_le_one _ _) (cap_nonneg ht (L.nonnegV ω)) (cap_le_one _ _)

lemma cap_product (ht : 0 < t) :
    (∫ ω, cap t (L.U ω) * cap t (L.V ω) ∂L.P) = L.y t ^ 2 := by
  have he := (L.independent.comp (cap_meas t) (cap_meas t)).integral_fun_mul_eq_mul_integral
    (L.intU ht).aestronglyMeasurable (L.intV ht).aestronglyMeasurable
  rw [(L.same.comp (cap_meas t)).integral_eq, ← sq] at he
  exact he

lemma u_nonneg (hs : 0 < s) (ht : 0 < t) : 0 ≤ L.u t :=
  integral_nonneg fun ω => cap_nonneg ht (L.X_nonneg hs ω)

lemma laplace_eq (ht : 0 < t) :
    L.y t = 1 - Real.exp (-(t * η + d * L.u t)) := L.laplace t ht

lemma y_pos (hd : 0 < d) (hs : 0 < s) (hη : 0 < η) (ht : 0 < t) :
    0 < L.y t := by
  rw [L.laplace_eq ht]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (add_pos_of_pos_of_nonneg (mul_pos ht hη) (mul_nonneg hd.le (L.u_nonneg hs ht)))))

/-- Averaging the pointwise inequality, with no moment assumptions. -/
lemma mean_comparison (hs : 0 < s) (ha : 0 < α) (ha1 : α < 1) (hc : 0 < 1 - α * s)
    (ht : 0 < t) (ht1 : α ≤ cap t 1) :
    (α * cap t (1 - α * s)) * L.y t - α * (L.y t ^ 2) ≤
      cap t (1 - α * s) * L.u t := by
  let b := cap t (1 - α * s)
  have h := integral_mono (((L.intV ht).const_mul (α * b)).sub ((L.intUV ht).const_mul α))
    ((L.intX hs ht).const_mul b) (fun ω =>
      cap_comparison hs (L.nonnegU ω) (L.nonnegV ω) ha ha1 hc ht ht1)
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((L.intV ht).const_mul (α * b)) ((L.intUV ht).const_mul α),
    integral_const_mul, integral_const_mul, integral_const_mul, L.cap_product ht] at h
  exact h

lemma mean_deficit (hs : 0 < s) (ht : 0 < t) :
    L.y t ^ 2 ≤ (s * t^2 + 1) * (1 - F) := by
  have hi : Integrable (fun ω => deficit s (L.U ω) (L.V ω)) L.P := by
    have hω (ω) := mul_nonneg (L.nonnegU ω) (L.nonnegV ω)
    refine integrable_unit ((L.measU.mul L.measV).div
      (measurable_const.add (L.measU.mul L.measV))) ?_ ?_
    · exact fun ω => div_nonneg (hω ω) (add_nonneg hs.le (hω ω))
    · exact fun ω => (div_le_one (add_pos_of_pos_of_nonneg hs (hω ω))).mpr
        (le_add_of_nonneg_left hs.le)
  rw [L.radial, ← integral_const_mul, ← L.cap_product ht]
  exact integral_mono (L.intUV ht) (hi.const_mul _) fun ω =>
    cap_deficit hs (L.nonnegU ω) (L.nonnegV ω) ht

/-- A truncated mean forces a probability lower bound. -/
lemma tail_bound (hs : 0 < s) (ht : 0 < t) (δ : ℝ) (hδ : 0 < δ) :
    L.u t ≤ t * δ + L.P.real {ω | δ ≤ L.X ω} := by
  let A := {ω | δ ≤ L.X ω}
  have hm : MeasurableSet A := measurableSet_le measurable_const L.X_meas
  have hp : Integrable (A.indicator (fun _ => (1 : ℝ))) L.P :=
    (integrable_const (1 : ℝ)).indicator hm
  have h : (fun ω => cap t (L.X ω)) ≤ fun ω => t * δ + A.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    dsimp only
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact (cap_le_one _ _).trans (le_add_of_nonneg_left (mul_pos ht hδ).le)
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact (cap_le_linear _ _).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hω) ht.le)
  have h' := integral_mono (L.intX hs ht) ((integrable_const _).add hp) h
  simp only [Pi.add_apply] at h'
  rw [integral_add (integrable_const _) hp, integral_const,
    integral_indicator_const _ hm, probReal_univ, one_smul, smul_eq_mul, mul_one] at h'
  exact h'

end Law

/-- Two elementary inequalities from the Laplace identity. -/
lemma Law.laplace_bounds (L : Law d s η F) (hη : 0 < η) (ht : 0 < t) :
    d * L.u t * (1 - L.y t) ≤ L.y t ∧ L.y t ≤ t * η + d * L.u t := by
  rw [L.laplace_eq ht]
  let z := t * η + d * L.u t
  have hz : d * L.u t + 1 ≤ Real.exp z :=
    (add_le_add_left (le_add_of_nonneg_left (mul_pos ht hη).le : d * L.u t ≤ z) 1).trans
      (Real.add_one_le_exp z)
  have hk := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-z)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hk
  change d * L.u t * (1 - (1 - Real.exp (-z))) ≤ 1 - Real.exp (-z) ∧
    1 - Real.exp (-z) ≤ z
  constructor
  · linarith
  · linarith [Real.add_one_le_exp (-z)]

/-- The cancellation of the positive factor y yields a uniform,
explicit estimate, even before taking the limit in η. -/
theorem Law.lower_y (L : Law d s η F) (hd : 0 < d) (hs : 0 < s) (hη : 0 < η)
    (ha : 0 < α) (ha1 : α < 1) (hc : 0 < 1 - α * s)
    (ht : 0 < t) (ht1 : α ≤ cap t 1) :
    (d * α - 1) * cap t (1 - α * s) / (d * α * (1 + cap t (1 - α * s))) ≤ L.y t := by
  let b := cap t (1 - α * s)
  have hb : 0 < b := cap_pos ht hc
  have hy : 0 < L.y t := L.y_pos hd hs hη ht
  have hy' : 0 ≤ 1 - L.y t := by
    rw [L.laplace_eq ht, sub_sub_cancel]; exact (Real.exp_pos _).le
  have hlow : (α * b) * L.y t - α * L.y t ^ 2 ≤ b * L.u t :=
    L.mean_comparison hs ha ha1 hc ht ht1
  have h1 := mul_le_mul_of_nonneg_left hlow (mul_nonneg hd.le hy')
  have h2 := mul_le_mul_of_nonneg_left (L.laplace_bounds hη ht).1 hb.le
  have h3 : 0 ≤ d * α * (L.y t)^3 := by positivity
  change (d * α - 1) * b / (d * α * (1 + b)) ≤ L.y t
  apply (div_le_iff₀ (by positivity : 0 < d * α * (1 + b))).mpr
  apply le_of_mul_le_mul_left _ hy
  linarith

lemma choose_parameters (hd : 1 < d) (hsd : s < d) :
    ∃ α t : ℝ, 0 < α ∧ α < 1 ∧ 0 < 1 - α * s ∧ 1 < d * α ∧
      0 < t ∧ α ≤ cap t 1 := by
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hd hsd)
  have hb1 := (le_max_left 1 s).trans_lt hb
  have hbs := (le_max_right 1 s).trans_lt hb
  have hb0 : 0 < b := by linarith
  have ha : 1 / b < 1 := (div_lt_one hb0).mpr hb1
  refine ⟨1 / b, 1 / (1 - 1 / b), by positivity, ha, ?_, ?_,
    div_pos one_pos (sub_pos.mpr ha), cap_one ha⟩
  · rw [div_mul_eq_mul_div, one_mul]
    exact sub_pos.mpr ((div_lt_one hb0).mpr hbs)
  · rw [← mul_div_assoc, mul_one]
    exact (one_lt_div hb0).mpr hb'

theorem uniform_y (hd : 1 < d) (hs : 0 < s) (hsd : s < d) :
    ∃ t κ : ℝ, 0 < t ∧ 0 < κ ∧ ∀ {η F : ℝ}, 0 < η → ∀ L : Law d s η F, κ ≤ L.y t := by
  obtain ⟨α, t, ha, ha1, hc, hda, ht, ht1⟩ := choose_parameters hd hsd
  have hd0 := zero_lt_one.trans hd
  have hb := cap_pos ht hc
  exact ⟨t, (d * α - 1) * cap t (1 - α * s) / (d * α * (1 + cap t (1 - α * s))),
    ht, div_pos (mul_pos (sub_pos.mpr hda) hb) (by positivity),
    fun {_ _} hη L => L.lower_y hd0 hs hη ha ha1 hc ht ht1⟩

/-- Proposition 8: δ, β and η₀ work simultaneously for every law.
For the constants t, κ from uniform_y, use δ = κ/(4dt), β = κ/(4d)
and η₀ = κ/(2t). -/
theorem noncollapse (hd : 1 < d) (hs : 0 < s) (hsd : s < d) :
    ∃ δ β η₀ : ℝ, 0 < δ ∧ 0 < β ∧ 0 < η₀ ∧
      ∀ {η F : ℝ}, 0 < η → η < η₀ → ∀ L : Law d s η F, β ≤ L.P.real {ω | δ ≤ L.X ω} := by
  obtain ⟨t, κ, ht, hk, hy⟩ := uniform_y hd hs hsd
  have hd0 := zero_lt_one.trans hd
  let β := κ / (4 * d)
  let δ := β / t
  have hb : 0 < β := by unfold β; positivity
  have hδ : 0 < δ := div_pos hb ht
  refine ⟨δ, β, κ / (2 * t), hδ, hb, by positivity, ?_⟩
  intro η F hη hsmall L
  have h1 := (hy hη L).trans (L.laplace_bounds hη ht).2
  have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * t)).mp hsmall
  have h3 : 2 * β ≤ L.u t := by
    have hβ : β * (4 * d) = κ := div_mul_cancel₀ κ (by positivity)
    apply le_of_mul_le_mul_left _ hd0
    linarith
  have h4 : t * δ = β := mul_div_cancel₀ β ht.ne'
  linarith [L.tail_bound hs ht δ hδ]

theorem radial_gap (hd : 1 < d) (hs : 0 < s) (hsd : s < d) :
    ∃ κ η₀ : ℝ, 0 < κ ∧ 0 < η₀ ∧ ∀ {η F : ℝ}, 0 < η → η < η₀ → Law d s η F → F ≤ 1 - κ := by
  obtain ⟨t, κ, ht, hk, hy⟩ := uniform_y hd hs hsd
  have hpos : 0 < s * t^2 + 1 := by positivity
  refine ⟨κ^2 / (s * t^2 + 1), 1, by positivity, one_pos, ?_⟩
  intro η F hη _ L
  have h1 := (pow_le_pow_left₀ hk.le (hy hη L) 2).trans (L.mean_deficit hs ht)
  have h2 := (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact h1 :
    κ^2 ≤ (1 - F) * (s * t^2 + 1))
  linarith

/-- Sections 4–5: the limiting radial mass is strictly below one. -/
theorem limit_lt_one {f : ℝ → ℝ} (hd : 1 < d) (hs : 0 < s) (hsd : s < d)
    (h : ∀ η, 0 < η → Law d s η (f η)) (hl : Tendsto f (𝓝[>] 0) (𝓝 F)) : F < 1 := by
  obtain ⟨κ, η₀, hk, hη₀, hg⟩ := radial_gap hd hs hsd
  have hF : F ≤ 1 - κ := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη₀)]
      with η hη hη'
    exact hg hη hη' (h η hη)
  linarith

/-- The remaining direction of the edge criterion uses
x/(1+x) ≤ 1-exp(-x), rather than a truncation of the child count. -/
lemma rational_cap (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  apply (div_le_iff₀ (by positivity : 0 < 1 + x)).mpr
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

lemma deficit_le_caps (hs : 0 < s) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    deficit s U V ≤ cap 1 U + cap (1 / s) V := by
  have hV := rational_cap (V / s) (by positivity)
  have he : V / s / (1 + V / s) = V / (s + V) := by
    rw [div_div, mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
  rw [he] at hV
  unfold cap
  rw [one_mul, one_div, inv_mul_eq_div]
  apply le_trans _ (add_le_add (rational_cap _ hu) hV)
  unfold deficit
  have h0 : 0 < s + U * V := by positivity
  have h1 : 0 < 1 + U := by positivity
  have h2 : 0 < s + V := by positivity
  rw [div_add_div _ _ h1.ne' h2.ne']
  apply (div_le_div_iff₀ h0 (mul_pos h1 h2)).mpr
  linarith [show 0 ≤ U * s^2 + V * s + s * U * V + U^2 * V^2 by positivity]

lemma Law.deficit_upper (L : Law d s η F) (hs : 0 < s) :
    1 - F ≤ L.y 1 + L.y (1 / s) := by
  have hi : Integrable (fun ω => deficit s (L.U ω) (L.V ω)) L.P := by
    have hω (ω) := mul_nonneg (L.nonnegU ω) (L.nonnegV ω)
    refine integrable_unit ((L.measU.mul L.measV).div
      (measurable_const.add (L.measU.mul L.measV))) ?_ ?_
    · exact fun ω => div_nonneg (hω ω) (add_nonneg hs.le (hω ω))
    · exact fun ω => (div_le_one (add_pos_of_pos_of_nonneg hs (hω ω))).mpr
        (le_add_of_nonneg_left hs.le)
  have h := integral_mono hi ((L.intU one_pos).add (L.intV (div_pos one_pos hs)))
    (fun ω => deficit_le_caps hs (L.nonnegU ω) (L.nonnegV ω))
  simp only [Pi.add_apply] at h
  rw [integral_add (L.intU one_pos) (L.intV (div_pos one_pos hs)), ← L.radial] at h
  have he : (∫ ω, cap 1 (L.U ω) ∂L.P) = L.y 1 := (L.same.comp (cap_meas 1)).integral_eq
  rw [he] at h
  exact h

lemma Law.y_tail (L : Law d s η F) (hs : 0 < s) (δ : ℝ) :
    cap 1 (s * δ) * L.P.real {ω | δ ≤ L.X ω} ≤ L.y 1 := by
  let A := {ω | δ ≤ L.X ω}
  have hm : MeasurableSet A := measurableSet_le measurable_const L.X_meas
  have h : A.indicator (fun _ => cap 1 (s * δ)) ≤ fun ω => cap 1 (L.V ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · have hu := L.nonnegU ω
      have hv := L.nonnegV ω
      have hX : δ ≤ L.V ω / (s + L.U ω * L.V ω) := hω
      have hV : δ ≤ L.V ω / s := hX.trans (div_le_div_of_nonneg_left hv hs
        (le_add_of_nonneg_right (mul_nonneg hu hv)))
      rw [Set.indicator_of_mem hω]
      apply cap_mono one_pos
      rw [mul_comm]
      exact (le_div_iff₀ hs).mp hV
    · rw [Set.indicator_of_notMem hω]
      exact cap_nonneg one_pos (L.nonnegV ω)
  have hg := integral_mono ((integrable_const _).indicator hm) (L.intV one_pos) h
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm] at hg
  exact hg

/-- Convergence in probability for nonnegative messages even when the
probability space used for the recursion depends on η. -/
def VanishesInProbability {f : ℝ → ℝ} (L : ∀ η, 0 < η → Law d s η (f η)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : 0 < η,
    (L η hη).P.real {ω | δ ≤ (L η hη).X ω} < ε

/-- Section 4: the full edge criterion at a continuity radius. -/
theorem edge_criterion {f : ℝ → ℝ} (hd : 0 < d) (hs : 0 < s)
    (L : ∀ η, 0 < η → Law d s η (f η)) (hl : Tendsto f (𝓝[>] 0) (𝓝 F)) :
    F = 1 ↔ VanishesInProbability L := by
  have hlim : Tendsto (fun η => 1 - f η) (𝓝[>] 0) (𝓝 (1 - F)) :=
    tendsto_const_nhds.sub hl
  constructor
  · intro hF δ hδ ε hε
    let c := cap 1 (s * δ)
    have hc : 0 < c := cap_pos one_pos (mul_pos hs hδ)
    have hlim' := hlim.const_mul (s * (1 : ℝ)^2 + 1)
    rw [hF, sub_self, mul_zero] at hlim'
    filter_upwards [hlim'.eventually (eventually_lt_nhds
      (by positivity : 0 < (c * ε)^2))] with η hη
    intro hη0
    by_contra! hg
    have ht := (mul_le_mul_of_nonneg_left hg hc.le).trans ((L η hη0).y_tail hs δ)
    exact not_le.mpr hη ((pow_le_pow_left₀ (mul_pos hc hε).le ht 2).trans
      ((L η hη0).mean_deficit hs one_pos))
  · intro hv
    have hpos : 0 ≤ 1 - F := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with η hη
      rw [(L η hη).radial]
      apply integral_nonneg
      intro ω
      have h := mul_nonneg ((L η hη).nonnegU ω) ((L η hη).nonnegV ω)
      exact div_nonneg h (add_nonneg hs.le h)
    suffices h : 1 - F ≤ 0 by linarith
    by_contra! hb
    let C := (1 + 1 / s) + d * (1 + 1 / s + 2)
    have hC : 0 < C := by unfold C; positivity
    let a := (1 - F) / (2 * C)
    have ha : 0 < a := div_pos hb (by positivity)
    have hm : 1 - F ≤ C * a := by
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha),
        hv a ha a ha] with η hη hηa hp
      have heta : η ≤ a := le_of_lt hηa
      have hbd (t : ℝ) (ht : 0 < t) :
          (L η hη).y t ≤ t * a + d * (t * a + a) := by
        refine ((L η hη).laplace_bounds hη ht).2.trans
          (add_le_add (mul_le_mul_of_nonneg_left heta ht.le)
            (mul_le_mul_of_nonneg_left ?_ hd.le))
        exact ((L η hη).tail_bound hs ht a ha).trans (add_le_add_right (hp hη).le _)
      apply ((L η hη).deficit_upper hs).trans
      unfold C
      linarith [hbd 1 one_pos, hbd (1 / s) (div_pos one_pos hs)]
    have he : a * (2 * C) = 1 - F := div_mul_cancel₀ _ (by positivity)
    linarith

section Poisson

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Laplace transform of an independent finite family. -/
lemma iid_product (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y P)
    (hm : ∀ i, Measurable (Y i)) (A : Finset ℕ) :
    (∫ ω, ∏ i ∈ A, Y i ω ∂P) = ∏ i ∈ A, ∫ ω, Y i ω ∂P := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons j A hj ih =>
    have hA : Measurable (∏ i ∈ A, Y i) := by
      convert A.measurable_prod (f := Y) (fun i _ => hm i) using 1
      ext ω
      rw [Finset.prod_apply]
    have he := (hind.indepFun_finsetProd_of_notMem hm hj).symm.integral_fun_mul_eq_mul_integral
      (hm j).aestronglyMeasurable hA.aestronglyMeasurable
    simp only [← Finset.prod_apply, Finset.prod_cons, ← ih]
    exact he

set_option maxHeartbeats 900000 in
/-- Splitting the expectation into the disjoint events N=n and
using independence of the count and the entire sequence of marks. -/
theorem compound_poisson_cap {N : Ω → ℕ} {Z : ℕ → Ω → ℝ} {B X : Ω → ℝ}
    (hN : Measurable N) (hZ : ∀ i, Measurable (Z i))
    (hB : Measurable B) (hX : Measurable X) (hb : ∀ ω, 0 ≤ B ω)
    (hx : ∀ ω, 0 ≤ X ω) (hcount : ∀ n, P.real {ω | N ω = n} =
      Real.exp (-d) * d^n / (n.factorial : ℝ))
    (hmarks : iIndepFun Z P) (hiid : ∀ i, IdentDistrib (Z i) X P P)
    (hind : IndepFun N (fun ω i => Z i ω) P)
    (hsum : ∀ ω, B ω = η + ∑ i ∈ Finset.range (N ω), Z i ω)
    (ht : 0 < t) :
    (∫ ω, cap t (B ω) ∂P) =
      1 - Real.exp (-(t * η + d * ∫ ω, cap t (X ω) ∂P)) := by
  let g (x : ℝ) := Real.exp (-(t * x))
  have hg : Measurable g := (measurable_const.mul measurable_id).neg.exp
  have hgB : Integrable (fun ω => g (B ω)) P :=
    integrable_unit (hg.comp hB) (fun _ => (Real.exp_pos _).le)
      (fun ω => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (hb ω))))
  have hgX : Integrable (fun ω => g (X ω)) P :=
    integrable_unit (hg.comp hX) (fun _ => (Real.exp_pos _).le)
      (fun ω => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (hx ω))))
  let m := ∫ ω, g (X ω) ∂P
  let A (n : ℕ) := {ω | N ω = n}
  have hA (n : ℕ) : MeasurableSet (A n) := hN (measurableSet_singleton n)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro n k h
    exact Set.disjoint_left.mpr fun ω hn hk => h ((show N ω = n from hn).symm.trans hk)
  have hu : (⋃ n, A n) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨N ω, rfl⟩
  have hs := hasSum_integral_iUnion hA hd hgB.integrableOn
  rw [hu, setIntegral_univ] at hs
  have hmark (n : ℕ) : (∫ ω, ∏ i ∈ Finset.range n, g (Z i ω) ∂P) = m ^ n := by
    let Y : ℕ → Ω → ℝ := fun i => g ∘ Z i
    have hy : iIndepFun Y P := hmarks.comp (fun _ => g) (fun _ => hg)
    have he (i) : (∫ ω, Y i ω ∂P) = m := ((hiid i).comp hg).integral_eq
    change (∫ ω, ∏ i ∈ Finset.range n, Y i ω ∂P) = _
    rw [iid_product Y hy (fun i => hg.comp (hZ i))]
    simp only [he, Finset.prod_const, Finset.card_range]
  have hterm (n : ℕ) : (∫ ω in A n, g (B ω) ∂P) =
      g η * Real.exp (-d) * ((d * m) ^ n / (n.factorial : ℝ)) := by
    let θ : ℕ → ℝ := ({n} : Set ℕ).indicator (fun _ => (1 : ℝ))
    let ψ (z : ℕ → ℝ) := ∏ i ∈ Finset.range n, g (z i)
    have hθ : Measurable θ := measurable_const.indicator (measurableSet_singleton n)
    have hψ : Measurable ψ :=
      (Finset.range n).measurable_prod (f := fun i (z : ℕ → ℝ) => g (z i))
        (fun i _ => hg.comp (measurable_pi_apply i))
    have hprod := (hind.comp hθ hψ).integral_fun_mul_eq_mul_integral
      (hθ.comp hN).aestronglyMeasurable
      (hψ.comp (measurable_pi_iff.mpr hZ)).aestronglyMeasurable
    have hθeq : ∀ ω, θ (N ω) = (A n).indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases h : N ω = n <;> simp [θ, A, h]
    simp only [Function.comp_apply, hθeq] at hprod
    rw [integral_indicator_const _ (hA n), smul_eq_mul, mul_one] at hprod
    change (∫ ω, (A n).indicator (fun _ => (1 : ℝ)) ω *
      (∏ i ∈ Finset.range n, g (Z i ω)) ∂P) =
        P.real {ω | N ω = n} * (∫ ω, ∏ i ∈ Finset.range n, g (Z i ω) ∂P) at hprod
    rw [hcount n, hmark n] at hprod
    have hpoint : (A n).indicator (fun ω => g (B ω)) = fun ω =>
        g η * ((A n).indicator (fun _ => (1 : ℝ)) ω *
          (∏ i ∈ Finset.range n, g (Z i ω))) := by
      ext ω
      by_cases he : ω ∈ A n
      · rw [Set.indicator_of_mem he, Set.indicator_of_mem he, one_mul, hsum ω,
          show N ω = n from he]
        unfold g
        rw [mul_add, neg_add, Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
          Real.exp_sum]
      · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he, zero_mul, mul_zero]
    rw [← integral_indicator (hA n), hpoint, integral_const_mul, hprod, mul_pow]
    ring
  have hp := (NormedSpace.expSeries_div_hasSum_exp (d * m)).mul_left
    (g η * Real.exp (-d))
  have he := hs.unique (hp.congr_fun hterm)
  rw [← Real.exp_eq_exp_ℝ] at he
  change (∫ ω, 1 - g (B ω) ∂P) =
    1 - Real.exp (-(t * η + d * ∫ ω, 1 - g (X ω) ∂P))
  rw [integral_sub (integrable_const _) hgB, integral_sub (integrable_const _) hgX,
    integral_const, probReal_univ, one_smul, he]
  change 1 - Real.exp (-(t * η)) * Real.exp (-d) * Real.exp (d * m) =
    1 - Real.exp (-(t * η + d * (1 - m)))
  rw [← Real.exp_add, ← Real.exp_add]
  ring_nf

end Poisson

end

end SpectralEdge.Cavity
