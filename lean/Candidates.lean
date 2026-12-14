module

public import SelectSamples
public import ActualUpper
public import Concentration
public import LogUnique

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

def witness (z : ℂ) (n : ℕ) (ω : Ω n) (v : ℂ) :=
  average (kernel v) ω - average (kernel z) ω

theorem witness_meas (z : ℂ) (n : ℕ) : Measurable (Function.uncurry (witness z n)) := by
  have h (i : Fin n) : Measurable (fun p : Ω n × ℂ => kernel p.2 (eig p.1 i)) :=
    (measurable_snd.sub ((eig_measurable (n := n) i).comp measurable_fst)).norm.log
  exact ((Finset.measurable_sum _ (fun i _ => h i)).div_const (n:ℝ)).sub
    ((measurable_of_countable (fun ω : Ω n => average (kernel z) ω)).comp measurable_fst)

def honors (d : ℝ) (w : ℂ) : Prop :=
  ∀ᵐ z : ℂ ∂volume, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω | ε < |witness w n ω z - profile d w z|}) atTop (𝓝 0)

theorem typical (hd : 1 < d) (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    ∃ w, honors d w :=
  compare hd (fun _ he z => Envelope.concentrate hd he z) hs

def candidate (d : ℝ) (w : ℂ) (μ : Measure ℂ) : Prop :=
  (∀ᵐ z ∂μ, ‖z‖ ≤ Real.sqrt d + 1) ∧
    ∃ c : ℝ, ∀ᵐ z : ℂ ∂volume, Hole.L μ z = profile d w z + c

theorem candidate_unique {ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : candidate d w μ) (hν : candidate d w ν) : μ = ν := by
  obtain ⟨c,hc⟩ := hμ.2
  obtain ⟨b,hb⟩ := hν.2
  refine LogKernel.unique (c := c-b) hμ.1 hν.1 ?_
  filter_upwards [hc,hb] with z hz hz'
  rw [hz,hz']
  ring

theorem good_event (hd : 1 < d) {A : ∀ n, Set (Ω n)}
    (hA : ¬ Tendsto (fun n => law d n (A n)) atTop (𝓝 0)) :
    ¬ Tendsto (fun n => law d n (A n ∩ {ω | radius ω 1 ≤ Real.sqrt d + 1}))
      atTop (𝓝 0) := by
  intro h
  have hu := h.add (actual_upper hd 1 one_pos)
  rw [add_zero] at hu
  apply hA
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  exact (le_or_gt (radius ω 1) (Real.sqrt d + 1)).imp (fun a => ⟨hω,a⟩) id

theorem pick (hd : 1 < d) (hw : honors d w) {A : ∀ n, Set (Ω n)}
    (hA : ¬ Tendsto (fun n => law d n (A n)) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (x : ∀ n, Ω (s n)), StrictMono s ∧ (∀ n, x n ∈ A (s n)) ∧
      (∀ n, radius (x n) 1 ≤ Real.sqrt d + 1) ∧
      ∀ᵐ z : ℂ ∂volume, Tendsto (fun n => average (kernel z) (x n) -
        average (kernel w) (x n)) atTop (𝓝 (profile d w z)) := by
  obtain ⟨s,x,hs,hx,hg⟩ := select (good_event hd hA)
    (witness_meas w) (profile_meas hd w) hw
  exact ⟨s,x,hs,fun n => (hx n).1,fun n => (hx n).2,hg⟩

end SpectralEdge.ESD
end
