module

public import LogCircleAE
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
## A logarithmic potential determines its probability measure

Subtract two circular means to obtain a nonnegative, compactly supported
kernel. Normalize its mass and send its radius to zero. This avoids
interpreting the Laplacian of log as a distribution.
-/

@[expose] public section

namespace SpectralEdge.LogKernel
open MeasureTheory Filter Metric
open scoped Topology Real BoundedContinuousFunction
noncomputable section

variable {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R r c : ℝ}

private def bump (r : ℝ) (z : ℂ) :=
  Real.log (max r ‖z‖) - Real.log (max (r/2) ‖z‖)

private theorem bump_cont (hr : 0 < r) : Continuous (bump r) := by
  exact (Continuous.log (by fun_prop : Continuous fun z : ℂ => max r ‖z‖)
    (fun _ => (hr.trans_le (le_max_left _ _)).ne')).sub
    (Continuous.log (by fun_prop : Continuous fun z : ℂ => max (r/2) ‖z‖)
      (fun _ => ((half_pos hr).trans_le (le_max_left _ _)).ne'))

private theorem bump_nonneg (hr : 0 < r) (z : ℂ) : 0 ≤ bump r z :=
  sub_nonneg.mpr (Real.log_le_log ((half_pos hr).trans_le (le_max_left _ _))
    (max_le_max (half_le_self hr.le) le_rfl))

private theorem bump_zero (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z‖) : bump r z = 0 := by
  rw [bump,max_eq_right hz,max_eq_right ((half_le_self hr.le).trans hz), sub_self]

private def mass (r : ℝ) := ∫ z, bump r z

private theorem mass_pos (hr : 0 < r) : 0 < mass r := by
  have hc : HasCompactSupport (bump r) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) r)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hz (bump_zero hr h.le)
  have hz : bump r 0 ≠ 0 := by
    rw [bump,norm_zero,max_eq_left hr.le,max_eq_left (half_pos hr).le]
    exact (sub_pos.mpr (Real.log_lt_log (half_pos hr) (half_lt_self hr))).ne'
  exact (bump_cont hr).integral_pos_of_hasCompactSupport_nonneg_nonzero hc (bump_nonneg hr) hz

private def dens (r : ℝ) (z : ℂ) := bump r z / mass r

private theorem dens_nonneg (hr : 0 < r) (z : ℂ) : 0 ≤ dens r z :=
  div_nonneg (bump_nonneg hr z) (mass_pos hr).le

private theorem dens_mass (hr : 0 < r) (v : ℂ) : (∫ w, dens r (w-v)) = 1 := by
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self]
  unfold dens
  rw [integral_div]
  exact div_self (mass_pos hr).ne'

private theorem dens_integrable (hr : 0 < r) (v : ℂ) : Integrable (fun w => dens r (w-v)) := by
  by_contra h
  exact one_ne_zero ((dens_mass hr v).symm.trans (integral_undef h))

private theorem dens_eq (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hν : ∀ᵐ v ∂ν, ‖v‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Hole.L μ z = Hole.L ν z + c) (hr : 0 < r) :
    ∀ᵐ w : ℂ ∂volume, (∫ v, dens r (w-v) ∂μ) = ∫ v, dens r (w-v) ∂ν := by
  filter_upwards [clipped_eq hμ hν h hr,clipped_eq hμ hν h (half_pos hr)] with w h1 h2
  unfold dens bump
  rw [integral_div,integral_div,
    integral_sub (clip_integrable hμ hr w) (clip_integrable hμ (half_pos hr) w),
    integral_sub (clip_integrable hν hr w) (clip_integrable hν (half_pos hr) w)]
  change (clipped r μ w-clipped (r/2) μ w)/mass r =
    (clipped r ν w-clipped (r/2) ν w)/mass r
  rw [h1,h2,add_sub_add_right_eq_sub]

private def smooth (f : ℂ →ᵇ ℝ) (r : ℝ) (v : ℂ) :=
  ∫ w, f w * dens r (w-v)

private theorem integrable_inner (f : ℂ →ᵇ ℝ) (hr : 0 < r) (v : ℂ) :
    Integrable (fun w => f w * dens r (w-v)) := by
  refine ((dens_integrable hr v).const_mul ‖f‖).mono' ?_ ?_
  · have hm := (bump_cont hr).div_const (mass r)
    exact (f.continuous.mul (hm.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (dens_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm w) (dens_nonneg hr _)

private theorem norm_inner (f : ℂ →ᵇ ℝ) (hr : 0 < r) (v : ℂ) :
    (∫ w, ‖f w * dens r (w-v)‖) ≤ ‖f‖ := by
  calc
    _ ≤ ∫ w, ‖f‖ * dens r (w-v) := by
      apply integral_mono (integrable_inner f hr v).norm ((dens_integrable hr v).const_mul _)
      intro w
      simp only [norm_mul,Real.norm_eq_abs, abs_of_nonneg (dens_nonneg hr _)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm w) (dens_nonneg hr _)
    _ = _ := by rw [integral_const_mul,dens_mass hr,mul_one]

private theorem smooth_int (μ : Measure ℂ) [IsProbabilityMeasure μ] (f : ℂ →ᵇ ℝ) (hr : 0 < r) :
    Integrable (fun p : ℂ × ℂ => f p.2 * dens r (p.2-p.1)) (μ.prod volume) := by
  have hm : Continuous (fun p : ℂ × ℂ => f p.2 * dens r (p.2-p.1)) :=
    (f.continuous.comp continuous_snd).mul
      (((bump_cont hr).div_const _).comp (continuous_snd.sub continuous_fst))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (integrable_inner f hr),?_⟩
  refine (integrable_const ‖f‖).mono'
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  refine Eventually.of_forall fun v => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact norm_inner f hr v

private theorem smooth_point (f : ℂ →ᵇ ℝ) (v : ℂ) :
    Tendsto (fun r => smooth f r v) (𝓝[>] 0) (𝓝 (f v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hrd
  change 0 < r at hr
  change r < δ at hrd
  rw [dist_eq_norm]
  have he : smooth f r v - f v = ∫ w, f w*dens r (w-v) - f v*dens r (w-v) := by
    rw [integral_sub (integrable_inner f hr v) ((dens_integrable hr v).const_mul _),
      integral_const_mul,dens_mass hr,mul_one,smooth]
  rw [he]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ w, (ε/2)*dens r (w-v) := by
      refine integral_mono ((integrable_inner f hr v).sub
        ((dens_integrable hr v).const_mul (f v))).norm ((dens_integrable hr v).const_mul _) ?_
      intro w
      simp only [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (dens_nonneg hr _)]
      by_cases h : ‖w-v‖ < r
      · have hdist : dist w v < δ := by rw [dist_eq_norm]; exact h.trans hrd
        have hlt := hf hdist
        rw [dist_eq_norm,Real.norm_eq_abs] at hlt
        exact mul_le_mul_of_nonneg_right hlt.le (dens_nonneg hr _)
      · simp [dens,bump_zero hr (le_of_not_gt h)]
    _ = _ := by rw [integral_const_mul,dens_mass hr,mul_one]

private theorem smooth_limit (μ : Measure ℂ) [IsProbabilityMeasure μ] (f : ℂ →ᵇ ℝ) :
    Tendsto (fun r => ∫ v, smooth f r v ∂μ) (𝓝[>] 0) (𝓝 (∫ v, f v ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) ?_ ?_
    (integrable_const _) (Eventually.of_forall (smooth_point f))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (smooth_int μ f hr).integral_prod_left.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact Eventually.of_forall fun v => (norm_integral_le_integral_norm _).trans
      (norm_inner f hr v)

/-- Compactly supported probability measures with potentials differing
by a constant almost everywhere coincide. -/
theorem unique {R c : ℝ} {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Hole.L μ z = Hole.L ν z + c) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  refine tendsto_nhds_unique (smooth_limit μ f) ((smooth_limit ν f).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  unfold smooth
  rw [integral_integral_swap (f := fun v w => f w * dens r (w-v)) (smooth_int ν f hr),
    integral_integral_swap (f := fun v w => f w * dens r (w-v)) (smooth_int μ f hr)]
  apply integral_congr_ae
  filter_upwards [dens_eq hμ hν h hr] with w hw
  rw [integral_const_mul,integral_const_mul,hw]

end
end SpectralEdge.LogKernel
