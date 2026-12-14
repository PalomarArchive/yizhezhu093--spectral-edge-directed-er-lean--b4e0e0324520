module

public import WeakLimit
public import Bottom

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

theorem theorem_one [IsProbabilityMeasure μ] (hd : 1 < d) (hw : Weak d μ)
    (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    {z : ℂ | Radial.supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
    IsGreatest ((fun z : ℂ => ‖z‖) '' {z | Radial.supported μ z}) (Real.sqrt d) := by
  have h := (Envelope.conclusions hd hw (actual_upper hd) hs).1
  refine ⟨h,?_⟩
  rw [h]
  have he : ‖(Real.sqrt d : ℂ)‖ = Real.sqrt d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨⟨(Real.sqrt d : ℂ), ?_, he⟩, ?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using he.le
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz

theorem spectral_edge (hd : 1 < d) (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0)) := by
  obtain ⟨μ,hm,hw⟩ := exists_weak hd hs
  have h := (Envelope.conclusions hd hw (actual_upper hd) hs).2
  exact ⟨h.1,h.2.1⟩

theorem from_window (hd : 1 < d) (hs : ∀ᵐ z : ℂ ∂volume, Bottom.window z (law d)) :
    (∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ Weak d μ ∧
      {z : ℂ | Radial.supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
      IsGreatest ((fun z : ℂ => ‖z‖) '' {z | Radial.supported μ z}) (Real.sqrt d) ∧
      ENNReal.ofReal (Real.exp (-d)) ≤ μ {0}) ∧
    ModelEdge.Edge d ∧
    (∀ r : ℝ, r < Real.sqrt d → ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0)) := by
  have hl : ∀ᵐ z ∂volume, SmallLog d z := by
    filter_upwards [hs,Bottom.small hd] with z hz hh
    exact hh hz
  obtain ⟨μ,hm,hw⟩ := exists_weak hd hl
  have h := theorem_one hd hw hl
  exact ⟨⟨μ,hm,hw,h.1,h.2,zero_atom hd hw⟩,spectral_edge hd hl⟩

end SpectralEdge.ESD
end
