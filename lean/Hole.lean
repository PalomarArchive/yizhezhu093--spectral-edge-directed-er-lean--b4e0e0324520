module

public import Support
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace SpectralEdge.Hole
open MeasureTheory Filter Topology Metric
noncomputable section
set_option maxHeartbeats 800000

def L (μ : Measure ℂ) (w : ℂ) := ∫ v, Real.log ‖w-v‖ ∂μ
def G (μ : Measure ℂ) (w : ℂ) := ∫ v, (w-v)⁻¹ ∂μ

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {R ε : ℝ} {z w : ℂ}

omit [IsProbabilityMeasure μ] in
private lemma away (hzero : μ (ball z ε) = 0) (hw : w ∈ ball z ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ v ∂μ, ∀ x ∈ ball w δ, δ ≤ ‖x-v‖ := by
  let δ := (ε-dist w z)/2
  have hp : 0 < δ := half_pos (sub_pos.mpr (mem_ball.mp hw))
  have h : ∀ᵐ v ∂μ, v ∉ ball z ε := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hzero
  refine ⟨δ, hp, ?_⟩
  filter_upwards [h] with v hv
  intro x hx
  have h₁ : ε ≤ dist v z := le_of_not_gt hv
  have h₂ : dist x w < δ := hx
  have h₃ := (dist_triangle v x z).trans (add_le_add le_rfl (dist_triangle x w z))
  rw [dist_comm v x, dist_eq_norm x v] at h₃
  unfold δ at *
  linarith only [h₁, h₂, h₃]

private lemma log_bound {v x : ℂ} {δ : ℝ} (hd : 0 < δ) (hv : ‖v‖ ≤ R)
    (hx : x ∈ ball w δ) (h : δ ≤ ‖x-v‖) :
    ‖Real.log ‖x-v‖‖ ≤ ‖w‖ + δ + R + δ⁻¹ := by
  have h₁ := Real.log_le_self (norm_nonneg (x-v))
  have h₂ := Real.log_le_self (inv_nonneg.mpr (norm_nonneg (x-v)))
  rw [Real.log_inv] at h₂
  have h₃ := inv_anti₀ hd h
  have h₄ := norm_sub_le x v
  have h₅ := norm_le_norm_add_norm_sub w x
  rw [norm_sub_rev] at h₅
  have h₆ := mem_ball.mp hx
  rw [dist_eq_norm] at h₆
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hv, norm_nonneg (x-v),
    inv_pos.mpr hd]

theorem integrable (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hzero : μ (ball z ε) = 0)
    (hw : w ∈ ball z ε) : Integrable (fun v => Real.log ‖w-v‖) μ := by
  obtain ⟨δ, hd, ha⟩ := away hzero hw
  refine (integrable_const (‖w‖ + δ + R + δ⁻¹)).mono'
    (measurable_const.sub measurable_id).norm.log.aestronglyMeasurable ?_
  filter_upwards [ha, hR] with v hv hv'
  exact log_bound hd hv' (mem_ball_self hd) (hv w (mem_ball_self hd))

theorem continuous (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hzero : μ (ball z ε) = 0) :
    ContinuousOn (L μ) (ball z ε) := by
  intro w hw
  obtain ⟨δ, hd, ha⟩ := away hzero hw
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := fun x v : ℂ => Real.log ‖x-v‖)
    (Eventually.of_forall fun x => (measurable_const.sub measurable_id).norm.log.aestronglyMeasurable)
    ?_ (integrable_const (‖w‖ + δ + R + δ⁻¹)) ?_
  · filter_upwards [ball_mem_nhds w hd] with x hx
    filter_upwards [ha, hR] with v hv hv'
    exact log_bound hd hv' hx (hv x hx)
  · filter_upwards [ha] with v hv
    exact (continuousAt_id.sub continuousAt_const).norm.log (hd.trans_le
      (hv w (mem_ball_self hd))).ne'

private lemma log_norm_deriv {f : ℝ → ℂ} {a : ℝ} {p : ℂ}
    (hf : HasDerivAt f p a) (hn : f a ≠ 0) :
    HasDerivAt (fun x => Real.log ‖f x‖) (p / f a).re a := by
  have hr : HasDerivAt (fun t => (f t).re) p.re a :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hf
  have hi : HasDerivAt (fun t => (f t).im) p.im a :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hf
  have hsq : HasDerivAt (fun t => Complex.normSq (f t))
      (p.re*(f a).re + (f a).re*p.re + (p.im*(f a).im + (f a).im*p.im)) a := by
    simp only [Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  have hl := (hsq.log (Complex.normSq_pos.mpr hn).ne').div_const 2
  have he (x : ℂ) : Real.log (Complex.normSq x)/2 = Real.log ‖x‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    norm_num
  simp only [he] at hl
  convert hl using 1
  rw [Complex.div_re]
  ring

private lemma inv_int (hzero : μ (ball z ε) = 0) (hw : w ∈ ball z ε) :
    Integrable (fun v => (w-v)⁻¹) μ := by
  obtain ⟨δ, hd, ha⟩ := away hzero hw
  refine (integrable_const δ⁻¹).mono' (measurable_const.sub measurable_id).inv.aestronglyMeasurable ?_
  filter_upwards [ha] with v hv
  rw [norm_inv]
  exact inv_anti₀ hd (hv w (mem_ball_self hd))

theorem G_diff (hzero : μ (ball z ε) = 0) (hw : w ∈ ball z ε) :
    DifferentiableAt ℂ (G μ) w := by
  obtain ⟨δ, hd, ha⟩ := away hzero hw
  have hm (x : ℂ) : Measurable (fun v => (x-v)⁻¹) := (measurable_const.sub measurable_id).inv
  have hm' (x : ℂ) : Measurable (fun v : ℂ => (-1:ℂ)/(x-v)^2) :=
    measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)
  have hb : ∀ᵐ v ∂μ, ∀ x ∈ ball w δ, ‖(-1:ℂ)/(x-v)^2‖ ≤ (1:ℝ)/δ^2 := by
    filter_upwards [ha] with v hv
    intro x hx
    rw [norm_div, norm_neg, norm_one, norm_pow]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hd)
      (pow_le_pow_left₀ hd.le (hv x hx) 2)
  have hf : ∀ᵐ v ∂μ, ∀ x ∈ ball w δ,
      HasDerivAt (fun y => (y-v)⁻¹) ((-1:ℂ)/(x-v)^2) x := by
    filter_upwards [ha] with v hv
    intro x hx
    exact ((hasDerivAt_id x).sub_const v).inv
      (norm_ne_zero_iff.mp (hd.trans_le (hv x hx)).ne')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x v : ℂ => (x-v)⁻¹) (F' := fun x v : ℂ => (-1:ℂ)/(x-v)^2)
    (ball_mem_nhds w hd) (Eventually.of_forall fun x => (hm x).aestronglyMeasurable)
    (inv_int hzero hw) (hm' w).aestronglyMeasurable hb (integrable_const _) hf).2.differentiableAt

set_option maxHeartbeats 2000000 in
/-- Directional differentiation of the potential along an affine line. -/
theorem along (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hzero : μ (ball z ε) = 0)
    {f : ℝ → ℂ} {p : ℂ} {a : ℝ} (hf : ∀ t, HasDerivAt f p t) (hw : f a ∈ ball z ε) :
    HasDerivAt (fun t => L μ (f t)) (p * G μ (f a)).re a := by
  obtain ⟨δ, hd, ha⟩ := away hzero hw
  obtain ⟨ρ, hρ, hb⟩ := Metric.continuousAt_iff.mp (hf a).continuousAt δ hd
  have hm (t : ℝ) : Measurable (fun v => Real.log ‖f t - v‖) :=
    (measurable_const.sub measurable_id).norm.log
  have hm' (t : ℝ) : Measurable (fun v => (p/(f t - v)).re) :=
    Complex.measurable_re.comp (measurable_const.div (measurable_const.sub measurable_id))
  have h₁ : ∀ᵐ v ∂μ, ∀ t ∈ ball a ρ,
      ‖(p/(f t - v)).re‖ ≤ ‖p‖/δ := by
    filter_upwards [ha] with v hv
    intro t ht
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg p) hd (hv _ (hb ht))
  have h₂ : ∀ᵐ v ∂μ, ∀ t ∈ ball a ρ, HasDerivAt
      (fun y => Real.log ‖f y-v‖) (p/(f t-v)).re t := by
    filter_upwards [ha] with v hv
    intro t ht
    exact log_norm_deriv ((hf t).sub_const v)
      (norm_ne_zero_iff.mp (hd.trans_le (hv _ (hb ht))).ne')
  have H : HasDerivAt (fun t => ∫ v, Real.log ‖f t - v‖ ∂μ) (∫ v, (p/(f a-v)).re ∂μ) a :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (E := ℝ) (s := ball a ρ) (bound := fun _ => ‖p‖ / δ)
      (F := fun (t : ℝ) v => Real.log ‖f t - v‖) (F' := fun t v => (p/(f t - v)).re)
      (ball_mem_nhds a hρ) (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
      (integrable hR hzero hw) (hm' a).aestronglyMeasurable h₁ (integrable_const (‖p‖ / δ)) h₂).2
  have h₃ : (∫ v, (p/(f a-v)).re ∂μ) = (p * G μ (f a)).re := by
    simp only [div_eq_mul_inv]
    exact (integral_re ((inv_int hzero hw).const_mul p)).trans
      (congrArg Complex.re (integral_const_mul p (fun v => (f a-v)⁻¹)))
  rw [h₃] at H
  unfold L
  exact H

private lemma line_deriv (w p : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => w + (s : ℂ)*p) p t := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
  simpa only [one_mul] using (h.mul_const p).const_add w

/-- Radiality in a ball forces the angular derivative to vanish:
the two tangent lines w ± tiw have equal norm for each real t. -/
theorem radial_im (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hzero : μ (ball z ε) = 0)
    (hrad : ∀ w ∈ ball z ε, ∀ w' ∈ ball z ε, ‖w‖ = ‖w'‖ → L μ w = L μ w')
    (hw : w ∈ ball z ε) : (w * G μ w).im = 0 := by
  have hd (p : ℂ) : HasDerivAt (fun t : ℝ => L μ (w + (t:ℂ)*p)) (p * G μ w).re 0 := by
    have hmem : w + ((0:ℝ):ℂ)*p ∈ ball z ε := by simpa using hw
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      along hR hzero (line_deriv w p) hmem
  have hin (p : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, w + (t:ℂ)*p ∈ ball z ε :=
    (line_deriv w p 0).continuousAt.eventually
      (isOpen_ball.eventually_mem (by simpa using hw : w + ((0:ℝ):ℂ)*p ∈ ball z ε))
  let p := Complex.I*w
  have hh : (fun t : ℝ => L μ (w + (t:ℂ)*p)) =ᶠ[𝓝 0]
      (fun t : ℝ => L μ (w + (t:ℂ)*(-p))) := by
    filter_upwards [hin p, hin (-p)] with t ht ht'
    apply hrad _ ht _ ht'
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, p,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
    ring
  have h := (hd p).unique ((hd (-p)).congr_of_eventuallyEq hh)
  rw [neg_mul, Complex.neg_re] at h
  unfold p at h
  rw [mul_assoc, Complex.I_mul_re] at h
  linarith

/-- A real-valued holomorphic function on an open ball is constant:
the derivatives in the two real coordinate directions have zero imaginary
parts, so the complex derivative must vanish. -/
private lemma real_holomorphic {F : ℂ → ℂ}
    (hf : ∀ w ∈ ball z ε, DifferentiableAt ℂ F w)
    (him : ∀ w ∈ ball z ε, (F w).im = 0)
    {x y : ℂ} (hx : x ∈ ball z ε) (hy : y ∈ ball z ε) : F x = F y := by
  refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z ε).isPreconnected
    (fun w hw => (hf w hw).differentiableWithinAt) ?_ hx hy
  intro w hw
  have ht (p : ℂ) : (p * deriv F w).im = 0 := by
    have hd : HasDerivAt F (deriv F w) (w + ((0:ℝ):ℂ)*p) := by
      simpa using (hf w hw).hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => F (w + (t:ℂ)*p)) (p * deriv F w) 0 := by
      have h1 := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (line_deriv w p 0)
      simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h1
    have hi : HasDerivAt (fun t : ℝ => (F (w + (t:ℂ)*p)).im) (p * deriv F w).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hl
    have hin : ∀ᶠ t : ℝ in 𝓝 0, w + (t:ℂ)*p ∈ ball z ε :=
      (line_deriv w p 0).continuousAt.eventually
        (isOpen_ball.eventually_mem (by simpa using hw : w + ((0:ℝ):ℂ)*p ∈ ball z ε))
    exact (hi.congr_of_eventuallyEq (f₁ := fun _ => 0)
      (hin.mono fun t h => (him _ h).symm)).unique (hasDerivAt_const _ _)
  change deriv F w = 0
  exact Complex.ext (by simpa using ht Complex.I) (by simpa using ht 1)

theorem cauchy_constant (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hzero : μ (ball z ε) = 0)
    (hε : 0 < ε)
    (hrad : ∀ w ∈ ball z ε, ∀ w' ∈ ball z ε, ‖w‖ = ‖w'‖ → L μ w = L μ w') :
    ∃ k : ℝ, ∀ w ∈ ball z ε, w * G μ w = k := by
  have hm : ∀ x ∈ ball z ε, (x * G μ x).im = 0 := fun _ hx => radial_im hR hzero hrad hx
  refine ⟨(z * G μ z).re, fun w hw => ?_⟩
  have he := real_holomorphic (F := fun x => x * G μ x)
    (fun x hx => differentiableAt_id.mul (G_diff hzero hx)) hm hw (mem_ball_self hε)
  rw [he]
  exact Complex.ext rfl (hm _ (mem_ball_self hε))

private lemma radial_segment {a k : ℝ} (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (hzero : μ (ball z ε) = 0) (ha : a < ‖z‖) (hε : a ≤ ε)
    (hk : ∀ x ∈ ball z ε, x * G μ x = k) (hw : w ∈ ball z a) :
    L μ w - k * Real.log ‖w‖ = L μ z - k * Real.log ‖z‖ := by
  let f (t : ℝ) := z + (t:ℂ)*(w-z)
  have hin (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : f t ∈ ball z a := by
    rw [mem_ball, dist_eq_norm, show f t - z = (t:ℂ)*(w-z) by unfold f; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
      (by rw [← dist_eq_norm]; exact hw)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun s => L μ (f s) - k * Real.log ‖f s‖) 0 t := by
    have hh : f t ∈ ball z ε := ball_subset_ball hε (hin t ht)
    have hn : f t ≠ 0 := by
      intro h
      have hb := hin t ht
      rw [h, mem_ball, dist_zero_left] at hb
      exact (not_lt_of_ge ha.le) hb
    have hd : ∀ s, HasDerivAt f (w-z) s := line_deriv z _
    have hl := (along hR hzero hd hh).sub ((log_norm_deriv (hd t) hn).const_mul k)
    have he : (w-z) * G μ (f t) = (k:ℂ) * ((w-z)/f t) := by
      rw [← hk _ hh]
      field_simp
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, sub_self] at hl
    exact hl
  have hi := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (C := 0) (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hi
  simpa [f] using hi

/-- In a massless ball away from the origin the radial potential is
affine in the logarithmic radius. The coefficient is the constant value
of w times its Cauchy transform. -/
theorem affine (hR : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hzero : μ (ball z ε) = 0)
    (hε : 0 < ε) (hz : z ≠ 0)
    (hrad : ∀ w ∈ ball z ε, ∀ w' ∈ ball z ε, ‖w‖ = ‖w'‖ → L μ w = L μ w') :
    ∃ a C k : ℝ, 0 < a ∧ a < ‖z‖ ∧
      ∀ w ∈ ball z a, L μ w = C + k * Real.log ‖w‖ := by
  obtain ⟨k, hk⟩ := cauchy_constant hR hzero hε hrad
  obtain ⟨a, ha, hb⟩ := exists_between (lt_min hε (norm_pos_iff.mpr hz))
  have he := hb.trans_le (min_le_left _ _)
  have hn := hb.trans_le (min_le_right _ _)
  exact ⟨a, L μ z - k * Real.log ‖z‖, k, ha, hn,
    fun _ hw => sub_eq_iff_eq_add.mp (radial_segment hR hzero hn he.le hk hw)⟩

end
end SpectralEdge.Hole
