module

public import LogCircle

/-!
## Averaging the potential of a compactly supported measure

Almost every center has a boundary circle of measure zero. The
positive part of the logarithm is bounded; the circular mean then
bounds the integral of its negative part, justifying Fubini.
-/

@[expose] public section

namespace SpectralEdge.LogKernel
open MeasureTheory Filter Metric
open scoped Topology Real
noncomputable section

variable {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R r c : ℝ}

private theorem boundary_null (μ : Measure ℂ) [IsProbabilityMeasure μ] (r : ℝ) :
    ∀ᵐ w : ℂ ∂volume, ∀ᵐ v ∂μ, ‖w-v‖ ≠ r := by
  rw [Measure.ae_ae_comm (p := fun w v : ℂ => ‖w-v‖ ≠ r)
    (measurableSet_eq_fun (measurable_fst.sub measurable_snd).norm measurable_const).compl]
  refine Eventually.of_forall fun v => ?_
  rw [ae_iff]
  simp only [not_not]
  rw [show {w : ℂ | ‖w-v‖ = r} = sphere v r by ext; simp [dist_eq_norm]]
  exact Measure.addHaar_sphere _ _ _

def clipped (r : ℝ) (μ : Measure ℂ) (w : ℂ) := ∫ v, Real.log (max r ‖w-v‖) ∂μ

theorem clip_integrable (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hr : 0 < r) (w : ℂ) :
    Integrable (fun v => Real.log (max r ‖w-v‖)) μ := by
  refine (integrable_const (r + ‖w‖ + R + |Real.log r|)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [hμ] with v hv
  have hx := Real.log_le_log hr (le_max_left r ‖w-v‖)
  have hy := Real.log_le_self (hr.le.trans (le_max_left r ‖w-v‖))
  rw [Real.norm_eq_abs,abs_le]
  rcases max_choice r ‖w-v‖ with h | h <;> constructor <;>
    linarith [norm_nonneg w, norm_nonneg v, norm_sub_le w v,
      abs_nonneg (Real.log r),neg_le_abs (Real.log r)]

private def sample (r : ℝ) (w : ℂ) (x : ℂ × ℝ) :=
  Real.log ‖(w-x.1) + r*phase x.2‖

private theorem log_sample_integrable (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hr : 0 < r)
    {w : ℂ} (hw : ∀ᵐ v ∂μ, ‖w-v‖ ≠ r) :
    Integrable (sample r w) (μ.prod angles) := by
  have hm : Measurable (sample r w) := by
    have := phase_continuous
    unfold sample
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨hw.mono fun _ h => (circle_mean hr h).1, ?_⟩
  let B := ‖w‖ + R + r
  refine (integrable_const ((2*π)*(2*B-Real.log r))).mono'
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hw,hμ] with v hv hR
  obtain ⟨hi,hmean⟩ := circle_mean hr hv
  change ‖∫ θ, ‖Real.log ‖w-v+r*phase θ‖‖ ∂angles‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hp (θ : ℝ) : ‖Real.log ‖w-v+r*phase θ‖‖ ≤ 2*B - Real.log ‖w-v+r*phase θ‖ := by
    have h1 := (Real.log_le_self (norm_nonneg (w-v+r*phase θ))).trans
      (norm_add_le (w-v) (r*phase θ))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,phase_norm,mul_one] at h1
    rw [Real.norm_eq_abs,abs_le]
    unfold B
    constructor <;> linarith [norm_nonneg w, norm_nonneg v, norm_sub_le w v]
  apply (integral_mono hi.norm ((integrable_const (2*B)).sub hi) hp).trans
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi,integral_const,angle_mass,smul_eq_mul,hmean,
    mul_sub]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.log_le_log hr (le_max_left _ _)) Real.two_pi_pos.le) _

theorem potential_mean (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hr : 0 < r) :
    ∀ᵐ w : ℂ ∂volume,
      Integrable (fun θ => Hole.L μ (w+r*phase θ)) angles ∧
      (∫ θ, Hole.L μ (w+r*phase θ) ∂angles) = (2*π) * clipped r μ w := by
  filter_upwards [boundary_null μ r] with w hw
  have hi := log_sample_integrable hμ hr hw
  have he (θ : ℝ) : Hole.L μ (w+r*phase θ) = ∫ v, sample r w (v,θ) ∂μ := by
    unfold Hole.L sample
    exact integral_congr_ae (Eventually.of_forall fun v => by
      simp only [add_sub_right_comm w ((r:ℂ)*phase θ) v])
  simp_rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := fun v θ => sample r w (v,θ)) hi,clipped,
    ← integral_const_mul]
  exact integral_congr_ae (hw.mono fun _ h => (circle_mean hr h).2)

private theorem pot_meas (μ : Measure ℂ) [IsProbabilityMeasure μ] : Measurable (Hole.L μ) := by
  have hm : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

set_option maxHeartbeats 800000 in
private theorem shifted_eq (h : ∀ᵐ z : ℂ ∂volume, Hole.L μ z = Hole.L ν z + c) (r : ℝ) :
    ∀ᵐ w : ℂ ∂volume, ∀ᵐ θ ∂angles,
      Hole.L μ (w+r*phase θ) = Hole.L ν (w+r*phase θ) + c := by
  have ht : Measurable (fun p : ℂ × ℝ => p.1 + r*phase p.2) :=
    measurable_fst.add (measurable_const.mul (phase_continuous.measurable.comp measurable_snd))
  rw [Measure.ae_ae_comm (p := fun (w : ℂ) (θ : ℝ) =>
    Hole.L μ (w+r*phase θ) = Hole.L ν (w+r*phase θ) + c)
    (measurableSet_eq_fun ((pot_meas μ).comp ht) (((pot_meas ν).comp ht).add measurable_const))]
  exact Eventually.of_forall fun θ =>
    (measurePreserving_add_right volume ((r:ℂ)*phase θ)).quasiMeasurePreserving.ae h

theorem clipped_eq (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hν : ∀ᵐ v ∂ν, ‖v‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Hole.L μ z = Hole.L ν z + c) (hr : 0 < r) :
    ∀ᵐ w : ℂ ∂volume, clipped r μ w = clipped r ν w + c := by
  filter_upwards [potential_mean hμ hr,potential_mean hν hr,shifted_eq h r] with w ha hb he
  have hv := integral_congr_ae he
  rw [ha.2,integral_add hb.1 (integrable_const _),hb.2,integral_const,angle_mass,
    smul_eq_mul,← mul_add] at hv
  exact mul_left_cancel₀ Real.two_pi_pos.ne' hv

end
end SpectralEdge.LogKernel
