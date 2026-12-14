module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic

/-!
## Stability of a simple zero from a high-order differential identity

If (1-dz)F' + dF vanishes to high order at zero, then F'' is
uniformly small on a smaller disk surrounding 1/d.  This gives
injectivity and simplicity without a zero-counting theorem.
-/

@[expose] public section

namespace SpectralEdge.EdgeDisk
open Filter Topology Metric
noncomputable section

variable {r s R B d : ℝ} {F : ℂ → ℂ}

private theorem deriv_diff (h : Differentiable ℂ F) : Differentiable ℂ (deriv F) :=
  differentiableOn_univ.mp (h.differentiableOn.deriv isOpen_univ)

private theorem deriv_bound (h : Differentiable ℂ F) (hR : r < R)
    (hf : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ B) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖deriv F z‖ ≤ B/(R-r) := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hR) h.diffContOnCl
  intro w hw
  rw [mem_sphere,dist_eq_norm] at hw
  exact hf w (by linarith [
    show ‖w‖ ≤ ‖w-z‖ + ‖z‖ by simpa using norm_add_le (w-z) z])

private theorem max_bound (h : Differentiable ℂ F) (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z‖ = r → ‖F z‖ ≤ B) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ B := by
  rcases hz.eq_or_lt with he | he
  · exact hf z he
  have hB := (norm_nonneg _).trans (hf (r:ℂ) (by simp [abs_of_pos hr]))
  by_contra! hbad
  have hp := hB.trans_lt hbad
  have hrz := sub_pos.mpr he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hrz hr) ((div_lt_one hp).mpr hbad)
  let G (w : ℂ) := (F w/F z)^k
  have hG : Differentiable ℂ G := (h.div_const _).pow _
  have hm : z ∈ ball (0:ℂ) r := by simpa using he
  have hq : ∀ w ∈ sphere (0:ℂ) r, ‖(w-z)⁻¹ • G w‖ ≤ (B/‖F z‖)^k/(r-‖z‖) := by
    intro w hw
    rw [mem_sphere,dist_zero_right] at hw
    have ht := norm_sub_norm_le w z
    rw [hw] at ht
    rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    apply div_le_div₀ (by positivity) _ hrz ht
    rw [show G w = (F w/F z)^k from rfl,norm_pow,norm_div]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hf _ hw) hp.le) _
  have hs := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hq
  rw [hG.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hm,
    show G z = 1 by unfold G; rw [div_self (norm_pos_iff.mp hp),one_pow], norm_one,
    ← mul_div_assoc, le_div_iff₀ hrz,one_mul,mul_comm] at hs
  exact (not_lt_of_ge hs) ((lt_div_iff₀ hr).mp hk)

private theorem high_order {m : ℕ} (hr : 0 ≤ r) (hR : r < R)
    (h : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = z^m * G z)
    (hf : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ B) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ (r/R)^m * B := by
  obtain ⟨G,hG,he⟩ := h
  have hR' := hr.trans_lt hR
  have hs (w : ℂ) (hw : ‖w‖ = R) : ‖G w‖ ≤ B / R^m := by
    have h' := hf w hw.le
    rw [he,norm_mul,norm_pow,hw] at h'
    rwa [le_div_iff₀ (pow_pos hR' m),mul_comm]
  rw [he,norm_mul,norm_pow,div_pow,div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (max_bound hG hR' hs z (hz.trans hR.le)) (norm_nonneg _) (pow_nonneg hr _)

def residual (d : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  (1 - d*z) * deriv F z + d*F z

theorem residual_deriv (d : ℝ) (h : Differentiable ℂ F) (z : ℂ) :
    deriv (residual d F) z = (1 - d*z) * deriv (deriv F) z := by
  have h1 : HasDerivAt (fun y : ℂ => 1 - (d : ℂ) * y) (0 - (d : ℂ) * 1) z :=
    (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id' z).const_mul (d:ℂ))
  have h2 : HasDerivAt (residual d F)
      ((0 - (d : ℂ) * 1) * deriv F z + (1 - (d : ℂ) * z) * deriv (deriv F) z + (d : ℂ) * deriv F z) z :=
    (h1.mul ((deriv_diff h) z).hasDerivAt).add ((h z).hasDerivAt.const_mul (d:ℂ))
  exact h2.deriv.trans (by ring)

private theorem residual_diff (d : ℝ) (h : Differentiable ℂ F) :
    Differentiable ℂ (residual d F) := by
  have := deriv_diff h
  unfold residual
  fun_prop

private theorem residual_bound (hd : 0 < d) (hs : r < R)
    (h : Differentiable ℂ F) (hf : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖residual d F z‖ ≤ (1 + d*r)*(B/(R-r)) + d*B := by
  apply (norm_add_le _ _).trans
  have hn : ‖(d:ℂ)‖ = d := by simp [abs_of_pos hd]
  rw [norm_mul, norm_mul, hn]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hf z (hz.trans hs.le)) hd.le)
  refine mul_le_mul ?_ (deriv_bound h hs hf z hz) (norm_nonneg _) ?_
  · apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,hn]
    gcongr
  · have := (norm_nonneg z).trans hz
    positivity

private theorem second_bound (hd : 0 < d) (hr : 0 < r) (hd' : 1 < d*r)
    (hs : r < s) (h : Differentiable ℂ F)
    (hf : ∀ z : ℂ, ‖z‖ ≤ s → ‖residual d F z‖ ≤ B) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖deriv (deriv F) z‖ ≤ B/(s-r)/(d*r-1) := by
  apply max_bound (deriv_diff (deriv_diff h)) hr _ z hz
  intro w hw
  have he := deriv_bound (residual_diff d h) hs hf w hw.le
  rw [residual_deriv d h,norm_mul] at he
  have hl := norm_sub_norm_le ((d:ℂ)*w) (1:ℂ)
  rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, norm_one,
    norm_sub_rev] at hl
  rw [le_div_iff₀ (sub_pos.mpr hd'),mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans he

private theorem injective_of_deriv_close (hd : 0 < d) {C : ℝ} (hc : C < d)
    (h : Differentiable ℂ F) (hf : ∀ z : ℂ, ‖z‖ ≤ r → ‖deriv F z + d‖ ≤ C) :
    Set.InjOn F (closedBall 0 r) ∧ ∀ z, ‖z‖ ≤ r → deriv F z ≠ 0 := by
  have hn : ‖(d:ℂ)‖ = d := by simp [abs_of_pos hd]
  constructor
  · intro z hz w hw he
    let G (x : ℂ) := F x + d*x
    have hG (x : ℂ) : HasDerivAt G (deriv F x + d) x := by
      have h1 : HasDerivAt (fun y : ℂ => F y + (d : ℂ) * y) (deriv F x + (d : ℂ) * 1) x :=
        (h x).hasDerivAt.add ((hasDerivAt_id' x).const_mul (d:ℂ))
      simpa [G] using h1
    have hG' (x : ℂ) (hx : x ∈ closedBall (0:ℂ) r) : ‖deriv G x‖ ≤ C := by
      rw [(hG x).deriv]
      exact hf x (by simpa using hx)
    have hh := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hG x).differentiableAt) hG' hz hw
    unfold G at hh
    rw [he,add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hn] at hh
    by_contra hne
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr (sub_ne_zero.mpr
      (Ne.symm hne))))
  · intro z hz he
    have hh := hf z hz
    rw [he,zero_add,hn] at hh
    exact (not_lt_of_ge hh) hc

/-- A uniform deterministic exclusion criterion. The order m is chosen
using only the radii and a bound on F, independently of its degree and
of the function G witnessing the high-order identity. -/
theorem simple (hd : 0 < d) (hr : 0 < r) (hd' : 1 < d*r) (hR : r < R) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ F : ℂ → ℂ, Differentiable ℂ F → F 0 = 1 →
      (∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ B) →
      (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, residual d F z = z^m * G z) →
      Set.InjOn F (closedBall 0 r) ∧ ∀ z, ‖z‖ ≤ r → deriv F z ≠ 0 := by
  obtain ⟨s,hrs,hsR⟩ := exists_between hR
  obtain ⟨t,hst,htR⟩ := exists_between hsR
  have hs := hr.trans hrs
  have ht := hs.trans hst
  let D := (1+d*t)*(B/(R-t)) + d*B
  let C (m : ℕ) := ((s/t)^m*D)/(s-r)/(d*r-1)
  have hlim : Tendsto (fun m => C m * r) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hs ht).le
      ((div_lt_one ht).mpr hst)
    simpa [C] using ((((h1.mul_const D).div_const (s-r)).div_const (d*r-1)).mul_const r)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hd] with m hm hsmall
  intro F h h0 hb he
  have h1 : ∀ z, ‖z‖ ≤ s → ‖residual d F z‖ ≤ (s/t)^m*D :=
    high_order hs.le hst he (residual_bound hd htR h hb)
  have h2 : ∀ z, ‖z‖ ≤ r → ‖deriv (deriv F) z‖ ≤ C m :=
    second_bound hd hr hd' hrs h h1
  have hc : 0 ≤ C m := (norm_nonneg _).trans (h2 0 (by simpa using hr.le))
  have h3 : deriv F 0 = -d := by
    obtain ⟨G,_,hg⟩ := he
    have hh := hg 0
    simpa [residual, h0, zero_pow hm.ne', ← eq_neg_iff_add_eq_zero] using hh
  apply injective_of_deriv_close hd hsmall h
  intro z hz
  have hh := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => deriv_diff h x) (fun x hx => h2 x (by simpa using hx))
    (mem_closedBall_self hr.le) (show z ∈ closedBall (0:ℂ) r by simpa using hz)
  rw [h3, sub_neg_eq_add, sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hz hc)

end
end SpectralEdge.EdgeDisk
