module

public import MainResults

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

variable {P : ∀ n, Measure (Ω n)}

def close (d : ℝ) (P : ∀ n, Measure (Ω n)) :=
  Tendsto (fun n => ⨆ E : Set (Ω n), |(law d n).real E - (P n).real E|) atTop (𝓝 0)

theorem transfer (ht : close d P) {A : ∀ n, Set (Ω n)}
    (h : Tendsto (fun n => P n (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => law d n (A n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have ht' := ht.add h₁
  rw [add_zero] at ht'
  have h₂ : Tendsto (fun n => (law d n).real (A n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => measureReal_nonneg) ?_
    intro n
    rw [← sub_le_iff_le_add]
    exact (le_abs_self _).trans (le_ciSup (f := fun E : Set (Ω n) => |(law d n).real E - (P n).real E|) (Set.finite_range _).bddAbove (A n))
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h₂

theorem transfer_window (ht : close d P) (h : Bottom.window z P) :
    Bottom.window z (law d) := by
  intro ε he b hb
  obtain ⟨a,ha,ha',hl⟩ := h ε he b hb
  exact ⟨a,ha,ha',transfer ht hl⟩

end SpectralEdge.ESD
end
