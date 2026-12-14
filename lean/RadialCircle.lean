module

public import LogCircleAE
public import LocalRadial

/-! # The radial potential at a generic radius

Rotating a Lebesgue-generic point by a fixed phase preserves the
pointwise convergence statement almost everywhere. Fubini then
identifies the limiting potential on almost every circle with its
circular average. No invariance of the limiting measure is assumed.
-/

@[expose] public section

namespace SpectralEdge.RadialCircle
open MeasureTheory Metric Filter LogKernel
open scoped Topology Real
noncomputable section

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {R : ℝ} {z v : ℂ}
  {f : ℝ → ℝ → ℝ}

private theorem measured (μ : Measure ℂ) [IsProbabilityMeasure μ] : Measurable (Hole.L μ) := by
  have hm : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem rotation
    (h : ∀ᵐ z : ℂ ∂volume, Tendsto (f ‖z‖) (𝓝[>] 0) (𝓝 (Hole.L μ z))) :
    ∀ᵐ z : ℂ ∂volume, ∀ᵐ θ ∂angles, Hole.L μ (phase θ*z) = Hole.L μ z := by
  have hm : Measurable (fun p : ℂ × ℝ => phase p.2 * p.1) :=
    (phase_continuous.measurable.comp measurable_snd).mul measurable_fst
  rw [Measure.ae_ae_comm (p := fun (z : ℂ) (θ : ℝ) => Hole.L μ (phase θ*z) = Hole.L μ z)
    (measurableSet_eq_fun ((measured μ).comp hm) ((measured μ).comp measurable_fst))]
  refine Eventually.of_forall fun θ => ?_
  have hθ := (LocalRadial.rotation (phase_norm θ)).quasiMeasurePreserving.ae h
  filter_upwards [hθ,h] with z hz hz'
  change Tendsto (f ‖phase θ*z‖) (𝓝[>] 0) (𝓝 (Hole.L μ (phase θ*z))) at hz
  rw [norm_mul,phase_norm,one_mul] at hz
  exact tendsto_nhds_unique hz hz'

private theorem boundary (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᵐ z : ℂ ∂volume, ∀ᵐ v ∂μ, ‖v‖ ≠ ‖z‖ := by
  rw [Measure.ae_ae_comm (p := fun z v : ℂ => ‖v‖ ≠ ‖z‖)
    (measurableSet_eq_fun measurable_snd.norm measurable_fst.norm).compl]
  refine Eventually.of_forall fun v => ?_
  rw [ae_iff]
  simp only [not_not]
  rw [show {z : ℂ | ‖v‖ = ‖z‖} = sphere 0 ‖v‖ by ext; simp [eq_comm]]
  exact Measure.addHaar_sphere _ _ _

private theorem mean (hz : 0 < ‖z‖) (hv : ‖v‖ ≠ ‖z‖) :
    Integrable (fun θ => Real.log ‖phase θ*z-v‖) angles ∧
    (∫ θ, Real.log ‖phase θ*z-v‖ ∂angles) = (2*π) * Real.log (max ‖z‖ ‖v‖) := by
  obtain ⟨u,hu,he⟩ := Radial.direction z
  have h0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hn : ‖-v/u‖ = ‖v‖ := by rw [norm_div,norm_neg,hu,div_one]
  have ht (θ : ℝ) : ‖phase θ*z-v‖ = ‖-v/u + (‖z‖:ℂ)*phase θ‖ := by
    have he' : phase θ*z-v = (-v/u + (‖z‖:ℂ)*phase θ)*u := by
      rw [add_mul,div_mul_cancel₀ _ h0]
      calc
        _ = phase θ*((‖z‖:ℂ)*u)-v := by rw [← he]
        _ = _ := by ring
    rw [he',norm_mul,hu,mul_one]
  have hm := circle_mean hz (show ‖-v/u‖ ≠ ‖z‖ from hn.trans_ne hv)
  rw [hn] at hm
  simp_rw [ht]
  exact hm

private def sample (z : ℂ) (x : ℂ × ℝ) := Real.log ‖phase x.2*z-x.1‖

private theorem sample_int (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (hz : 0 < ‖z‖)
    (hw : ∀ᵐ v ∂μ, ‖v‖ ≠ ‖z‖) : Integrable (sample z) (μ.prod angles) := by
  have hm : Measurable (sample z) := by
    have := phase_continuous
    unfold sample
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨hw.mono fun _ h => (mean hz h).1, ?_⟩
  let B := ‖z‖ + R
  refine (integrable_const ((2*π)*(2*B-Real.log ‖z‖))).mono'
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hw,hμ] with v hv hR
  obtain ⟨hi,hmean⟩ := mean hz hv
  change ‖∫ θ, ‖Real.log ‖phase θ*z-v‖‖ ∂angles‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hp (θ : ℝ) : ‖Real.log ‖phase θ*z-v‖‖ ≤ 2*B - Real.log ‖phase θ*z-v‖ := by
    have h1 := (Real.log_le_self (norm_nonneg (phase θ*z-v))).trans (norm_sub_le (phase θ*z) v)
    rw [norm_mul,phase_norm,one_mul] at h1
    rw [Real.norm_eq_abs,abs_le]
    unfold B
    constructor <;> linarith [norm_nonneg v]
  apply (integral_mono hi.norm ((integrable_const (2*B)).sub hi) hp).trans
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi,integral_const,angle_mass,smul_eq_mul,hmean,mul_sub]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.log_le_log hz (le_max_left _ _)) Real.two_pi_pos.le) _

theorem clipped_ae (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Tendsto (f ‖z‖) (𝓝[>] 0) (𝓝 (Hole.L μ z))) :
    ∀ᵐ z : ℂ ∂volume, 0 < ‖z‖ → Tendsto (f ‖z‖) (𝓝[>] 0) (𝓝 (clipped ‖z‖ μ 0)) := by
  filter_upwards [h,rotation h,boundary μ] with z hlim hrot hw hz
  have hi := sample_int hμ hz hw
  have he : (2*π) * Hole.L μ z = (2*π) * clipped ‖z‖ μ 0 := by
    calc
      _ = ∫ _ : ℝ, Hole.L μ z ∂angles := by rw [integral_const,angle_mass,smul_eq_mul]
      _ = ∫ θ, Hole.L μ (phase θ*z) ∂angles := (integral_congr_ae hrot).symm
      _ = ∫ v, ∫ θ, Real.log ‖phase θ*z-v‖ ∂angles ∂μ :=
        (integral_integral_swap (f := fun v θ => sample z (v,θ)) hi).symm
      _ = _ := by
        rw [clipped,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hw] with v hv
        simpa using (mean hz hv).2
  rw [mul_left_cancel₀ Real.two_pi_pos.ne' he] at hlim
  exact hlim

theorem dense (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Tendsto (f ‖z‖) (𝓝[>] 0) (𝓝 (Hole.L μ z)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, Tendsto (f r) (𝓝[>] 0) (𝓝 (clipped r μ 0)) := by
  obtain ⟨r,hl,hu⟩ := exists_between hab
  let S := (fun v : ℂ => ‖v‖) ⁻¹' Set.Ioo a b
  have ho : IsOpen S := isOpen_Ioo.preimage continuous_norm
  have hn : S.Nonempty :=
    ⟨(r:ℂ),by simpa [S,abs_of_pos (ha.trans hl)] using And.intro hl hu⟩
  by_contra ht
  apply (ho.measure_pos volume hn).ne'
  refine measure_mono_null ?_ (ae_iff.mp (clipped_ae hμ h))
  intro z hz hlim
  exact ht ⟨‖z‖,hz,hlim (ha.trans hz.1)⟩

end
end SpectralEdge.RadialCircle
