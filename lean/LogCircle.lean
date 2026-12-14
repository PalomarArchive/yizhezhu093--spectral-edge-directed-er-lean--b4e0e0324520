module

public import Hole
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
## Circular means of the logarithmic kernel

Use the Cauchy integral formula for log(1 + az) with |a| < 1.
The two cases of the result correspond to a point inside or outside
the circle; no regularity is assumed for the source measure.
-/

@[expose] public section

namespace SpectralEdge.LogKernel
open MeasureTheory Filter Metric
open scoped Topology Real ComplexConjugate
noncomputable section

def angles := volume.restrict (Set.Icc (0:ℝ) (2*π))

instance angles_finite : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

theorem angle_mass : angles.real Set.univ = 2*π := by
  rw [angles,measureReal_def, Measure.restrict_apply_univ,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal Real.two_pi_pos.le]

def phase := circleMap 0 1

theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase,norm_circleMap_zero]

theorem phase_ne (θ : ℝ) : phase θ ≠ 0 :=
  norm_ne_zero_iff.mp ((phase_norm θ).trans_ne one_ne_zero)

theorem phase_continuous : Continuous phase := continuous_circleMap _ _

private theorem small_mean {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (fun θ => Real.log ‖1+a*phase θ‖) angles ∧
    (∫ θ, Real.log ‖1+a*phase θ‖ ∂angles) = 0 := by
  let f (z : ℂ) := Complex.log (1+a*z)
  have hslit (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 + a*z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  have hd (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ f z :=
    (show DifferentiableAt ℂ (fun w => 1+a*w) z by fun_prop).clog (hslit z hz)
  have hdiff : DifferentiableOn ℂ f (closedBall 0 1) := by
    intro z hz
    exact (hd z (by simpa using hz)).differentiableWithinAt
  have hi : Integrable (fun θ => f (phase θ)) angles := by
    have hc : Continuous (fun θ => f (phase θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (hd _ (phase_norm θ).le).continuousAt.comp phase_continuous.continuousAt
    exact hc.integrableOn_Icc
  have he : (∫ θ, f (phase θ) ∂angles) = 0 := by
    have h := hdiff.circleIntegral_sub_inv_smul (mem_ball_self (by norm_num))
    rw [circleIntegral_def_Icc,show f 0 = 0 by simp [f],smul_zero] at h
    have hg (θ : ℝ) : deriv (circleMap 0 1) θ •
          ((circleMap 0 1 θ - 0)⁻¹ • f (circleMap 0 1 θ)) =
          Complex.I * f (phase θ) := by
      rw [deriv_circleMap,smul_eq_mul,smul_eq_mul,sub_zero]
      change phase θ * Complex.I * ((phase θ)⁻¹ * f (phase θ)) = _
      rw [mul_comm (phase θ),mul_assoc,mul_inv_cancel_left₀ (phase_ne θ)]
    simp_rw [hg,integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hi' : Integrable (fun θ => (f (phase θ)).re) angles := hi.re
  have he' : (∫ θ, (f (phase θ)).re ∂angles) = 0 := by
    simpa only [RCLike.re_eq_complex_re, he, Complex.zero_re] using integral_re hi
  simpa only [f,Complex.log_re] using And.intro hi' he'

private theorem small_case {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≠ r) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ ∀ θ : ℝ, ‖w + r*phase θ‖ = max r ‖w‖ * ‖1 + a*phase θ‖ := by
  have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
  rcases lt_or_gt_of_ne hw with h | h
  · refine ⟨conj (w/r),?_,?_⟩
    · rw [Complex.norm_conj,norm_div,hn,div_lt_one hr]
      exact h
    · intro θ
      have ht : phase θ * conj (phase θ) = 1 := by
        rw [Complex.mul_conj',phase_norm]
        norm_num
      have he : w + r*phase θ = (r:ℂ)*phase θ * conj (1 + conj (w/r)*phase θ) := by
        rw [map_add,map_one,map_mul,starRingEnd_self_apply]
        calc
          _ = (r:ℂ)*phase θ + (r:ℂ)*(w/r)*(phase θ * conj (phase θ)) := by
            rw [ht,mul_one,mul_div_cancel₀ _ (by exact_mod_cast hr.ne'),add_comm]
          _ = _ := by ring
      rw [he,norm_mul,norm_mul,Complex.norm_conj,hn,phase_norm,mul_one,max_eq_left h.le]
  · refine ⟨r/w,?_,?_⟩
    · rw [norm_div,hn,div_lt_one (hr.trans h)]
      exact h
    · intro θ
      have hw' := norm_pos_iff.mp (hr.trans h)
      have he : w + r*phase θ = w*(1+(r:ℂ)/w*phase θ) := by field_simp
      rw [he,norm_mul,max_eq_right h.le]

theorem circle_mean {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≠ r) :
    Integrable (fun θ => Real.log ‖w + r*phase θ‖) angles ∧
      (∫ θ, Real.log ‖w + r*phase θ‖ ∂angles) = (2*π)*Real.log (max r ‖w‖) := by
  obtain ⟨a,ha,he⟩ := small_case hr hw
  obtain ⟨hi,hm⟩ := small_mean ha
  have hs (θ : ℝ) : ‖1 + a*phase θ‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply Complex.slitPlane_ne_zero
    apply Complex.mem_slitPlane_of_norm_lt_one
    rwa [norm_mul,phase_norm,mul_one]
  have hc : max r ‖w‖ ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
  simp_rw [he, Real.log_mul hc (hs _)]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi,hm,add_zero,integral_const,angle_mass,smul_eq_mul]

end
end SpectralEdge.LogKernel
