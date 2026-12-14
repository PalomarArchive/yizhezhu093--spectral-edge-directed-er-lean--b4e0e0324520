module

public import EnvelopePoint

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open MeasureTheory Filter Topology Set Bernoulli ModelMoment LogKernel ModelEdge
open LogLimit Regularized Truncation Hermitization
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z : ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

def cut (μ : Measure ℂ) (R : ℝ) (z : ℂ) := ∫ w, floored R z w ∂μ

def bad (μ : Measure ℂ) (R δ : ℝ) (z : ℂ) (n : ℕ) : Set (Ω n) :=
  {ω | δ < |average (floored R z) ω - cut μ R z|}

def lossFn (R : ℝ) (z : ℂ) (ω : Ω n) :=
  |average (floored R z) ω - average (kernel z) ω|

theorem clipping (hw : Weak d μ) (hu : Upper d)
    (hi : Integrable (kernel z) μ)
    (hz : liminf (fun k : ℕ => liminf (fun n => joint d k μ n z) atTop) atTop = 0)
    (hδ : 0 < δ) :
    ∃ k : ℝ, |cut μ k z - Hole.L μ z| ≤ δ ∧
      Tendsto (fun n => law d n (bad μ k δ z n)) atTop (𝓝 0) ∧
      ∃ᶠ n in atTop, (∫ ω, lossFn k z ω ∂law d n) ≤ δ := by
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (‖z‖ + (Real.sqrt d + 1)))
  obtain ⟨k,hk',hkerr⟩ := (hk.and_frequently (frequently_lt_of_liminf_lt
    (by isBoundedDefault) (hz.trans_lt (ENNReal.ofReal_pos.mpr hδ)))).exists
  have hn := frequently_lt_of_liminf_lt (by isBoundedDefault) hkerr
  obtain ⟨n,hn'⟩ := hn.exists
  refine ⟨k,?_,floor_limit hw hu hk' hδ,?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    change ENNReal.ofReal |(∫ w, floored k z w ∂μ) - ∫ w, kernel z w ∂μ| ≤ _
    rw [← Real.enorm_eq_ofReal_abs, ← integral_sub (floor_int hw hu hk').1 hi]
    apply (enorm_integral_le_lintegral_enorm _).trans
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact (show meanLoss k μ z ≤ joint d k μ n z from le_self_add).trans hn'.le
  · refine hn.mono fun n h => ?_
    apply (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    unfold lossFn
    rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ (fun _ => abs_nonneg _))]
    exact (lintegral_mono (sampleLoss_majorant k z)).trans (le_add_self.trans h.le)

end SpectralEdge.Envelope
end
