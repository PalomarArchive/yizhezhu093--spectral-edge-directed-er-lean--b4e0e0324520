module

public import EnvelopeLimit
public import LogUnique
public import ActualUpper

/-! # Rotation invariance of the limiting eigenvalue law -/

@[expose] public section

namespace SpectralEdge.Manuscript
open MeasureTheory Filter Topology
noncomputable section

variable {d : ℝ} {μ : Measure ℂ}

private theorem rotated_log {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    Hole.L (μ.map (fun w => u*w)) z = Hole.L μ (u⁻¹*z) := by
  have hm : Measurable (fun w : ℂ => u*w) := by fun_prop
  have hf : Measurable (fun w : ℂ => Real.log ‖z-w‖) := by fun_prop
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  unfold Hole.L
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    change Real.log ‖z-u*w‖ = Real.log ‖u⁻¹*z-w‖
    rw [← show u*(u⁻¹*z-w) = z-u*w by rw [mul_sub,mul_inv_cancel_left₀ hn],
      norm_mul,hu,one_mul]

/-- The common radial approximants identify the potential at both
points outside a planar null set. Uniqueness of the logarithmic
potential then identifies the two measures. -/
theorem rotation [IsProbabilityMeasure μ] (hd : 1 < d) (hw : ModelEdge.Weak d μ)
    (hs : ∀ᵐ z ∂volume, ModelMoment.SmallLog d z) : Radial.rotational μ := by
  intro u hu S hS
  have hm : Measurable (fun w : ℂ => u*w) := by fun_prop
  let ν := μ.map (fun w => u*w)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hup := ModelEdge.actual_upper hd
  have hμ := LogKernel.support_bound hw hup
  have hν : ∀ᵐ w ∂ν, ‖w‖ ≤ Real.sqrt d + 1 := by
    refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr ?_
    filter_upwards [hμ] with w hw'
    simpa only [norm_mul,hu,one_mul] using hw'
  have h := Envelope.limit_ae hd hw hup hs
  have hi : ‖u⁻¹‖ = 1 := by rw [norm_inv,hu,inv_one]
  have he : ν = μ := by
    apply LogKernel.unique (c := 0) hν hμ
    filter_upwards [h,(LocalRadial.rotation hi).quasiMeasurePreserving.ae h] with z hz hz'
    change Tendsto (Envelope.radial d ‖u⁻¹*z‖) (𝓝[>] 0) (𝓝 (Hole.L μ (u⁻¹*z))) at hz'
    rw [norm_mul,hi,one_mul] at hz'
    rw [add_zero]
    exact (rotated_log hu z).trans (tendsto_nhds_unique hz' hz)
  exact (Measure.map_apply hm hS.measurableSet).symm.trans (congrArg (fun P : Measure ℂ => P S) he)

end
end SpectralEdge.Manuscript
