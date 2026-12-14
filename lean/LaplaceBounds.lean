module

public import Cavity

/-!
## Two-scale Laplace bounds for a single root

The lower estimate has no error term. On the branch where U V ≥ s,
the cap of the message dominates the entire exponential in U, provided
the two Laplace parameters have product at least two.
-/

@[expose] public section

namespace SpectralEdge.LaplaceBounds
open MeasureTheory ProbabilityTheory Cavity
noncomputable section

variable {d s η F t a b U V : ℝ}

lemma pointwise_upper (hs : 0 < s) (ht : 0 < t) (ha : 0 < a)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    cap t (message s U V) ≤ (1 - cap a U) * cap (t/s) V + t*a := by
  have hD : 0 < s + U*V := by positivity
  have hx : 0 ≤ message s U V := div_nonneg hV hD.le
  have hsmall : cap t (message s U V) ≤ cap (t/s) V := by
    have hm : message s U V ≤ V / s :=
      div_le_div_of_nonneg_left hV hs (le_add_of_nonneg_right (mul_nonneg hU hV))
    refine (cap_mono ht hm).trans_eq ?_
    unfold cap
    rw [div_mul_eq_mul_div, mul_div_assoc]
  have hprod : cap a U * cap t (message s U V) ≤ t*a := by
    refine (mul_le_mul (cap_le_linear a U) (cap_le_linear t (message s U V))
      (cap_nonneg ht hx) (mul_nonneg ha.le hU)).trans ?_
    unfold message
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    linarith only [show 0 ≤ t*a*s by positivity]
  linarith only [hprod, mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr (cap_le_one a U))]

lemma pointwise_lower (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hat : 2 ≤ a*t)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (1 - cap a U) * cap (t/(2*s)) V ≤ cap t (message s U V) := by
  have hD : 0 < s + U*V := by positivity
  have h0 := sub_nonneg.mpr (cap_le_one a U)
  have ht' : 0 < t/(2*s) := by positivity
  rcases le_total (U*V) s with h | h
  · have hm : V / (2*s) ≤ message s U V :=
      div_le_div_of_nonneg_left hV hD (by linarith)
    refine (mul_le_of_le_one_left (cap_nonneg ht' hV)
      (sub_le_self _ (cap_nonneg ha hU))).trans ?_
    refine le_trans ?_ (cap_mono ht hm)
    unfold cap
    rw [div_mul_eq_mul_div, mul_div_assoc]
  · have hx : 0 ≤ message s U V := div_nonneg hV hD.le
    have h1 : 1 ≤ (a*U)*(t*message s U V) := by
      unfold message
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (le_div_iff₀ hD).mpr
      linarith only [h, mul_le_mul_of_nonneg_right hat (mul_nonneg hU hV)]
    have h2 : 1 - cap a U ≤ 1 / (1 + a*U) := by
      have hr : a*U / (1 + a*U) ≤ cap a U := rational_cap _ (mul_nonneg ha.le hU)
      have he : 1 - a*U / (1 + a*U) = 1 / (1 + a*U) := by
        field_simp
        ring
      linarith only [hr, he]
    refine (mul_le_of_le_one_right h0 (cap_le_one _ _)).trans (h2.trans ?_)
    refine le_trans ?_ (rational_cap _ (mul_nonneg ht.le hx))
    apply (div_le_div_iff₀ (by positivity : 0 < 1 + a*U)
      (by positivity : 0 < 1 + t*message s U V)).mpr
    linarith only [h1]

variable (L : Law d s η F)

lemma product_int (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun ω => (1 - cap a (L.U ω)) * cap b (L.V ω)) L.P := by
  have hm : Measurable (fun ω => (1 - cap a (L.U ω)) * cap b (L.V ω)) :=
    (measurable_const.sub ((cap_meas a).comp L.measU)).mul ((cap_meas b).comp L.measV)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun ω => ?_
  have h0 := sub_nonneg.mpr (cap_le_one a (L.U ω))
  have h1 := cap_nonneg hb (L.nonnegV ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 h1)]
  exact mul_le_one₀ (sub_le_self _ (cap_nonneg ha (L.nonnegU ω))) h1 (cap_le_one _ _)

lemma product_mean (ha : 0 < a) (hb : 0 < b) :
    (∫ ω, (1 - cap a (L.U ω)) * cap b (L.V ω) ∂L.P) = (1 - L.y a) * L.y b := by
  have hc : Integrable (fun _ : L.Ω => (1 : ℝ)) L.P := integrable_const _
  have hI : Integrable (fun ω => 1 - cap a (L.U ω)) L.P := hc.sub (L.intU ha)
  have hm : Measurable (fun v : ℝ => 1 - cap a v) := measurable_const.sub (cap_meas a)
  have hp := (L.independent.comp hm (cap_meas b)).integral_fun_mul_eq_mul_integral
    hI.aestronglyMeasurable (L.intV hb).aestronglyMeasurable
  have he : (∫ ω, cap a (L.U ω) ∂L.P) = L.y a := (L.same.comp (cap_meas a)).integral_eq
  refine hp.trans ?_
  change ((∫ ω, 1 - cap a (L.U ω) ∂L.P) * L.y b) = _
  rw [integral_sub hc (L.intU ha), integral_const, probReal_univ, one_smul, he]

theorem upper (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) :
    L.u t ≤ (1 - L.y a) * L.y (t/s) + t*a := by
  have hi := product_int L ha (div_pos ht hs)
  have hc : Integrable (fun _ : L.Ω => t*a) L.P := integrable_const _
  have h := integral_mono (L.intX hs ht) (hi.add hc) (fun ω =>
    pointwise_upper hs ht ha (L.nonnegU ω) (L.nonnegV ω))
  simp only [Pi.add_apply] at h
  rw [integral_add hi hc, integral_const, probReal_univ, one_smul,
    product_mean L ha (div_pos ht hs)] at h
  exact h

theorem lower (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hat : 2 ≤ a*t) :
    (1 - L.y a) * L.y (t/(2*s)) ≤ L.u t := by
  have hb : 0 < t/(2*s) := by positivity
  rw [← product_mean L ha hb]
  exact integral_mono (product_int L ha hb) (L.intX hs ht)
    (fun ω => pointwise_lower hs ht ha hat (L.nonnegU ω) (L.nonnegV ω))

end
end SpectralEdge.LaplaceBounds
