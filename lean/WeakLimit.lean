module

public import Candidates
public import ESDCluster

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

theorem exists_candidate (hd : 1 < d) (hw : honors d w) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ candidate d w μ := by
  have h : ¬ Tendsto (fun n => law d n univ) atTop (𝓝 0) := by
    simp
  obtain ⟨s,x,hs,_,hx,hg⟩ := pick (A := fun _ => univ) hd hw h
  obtain ⟨μ,hm,_,c,_,hμ,hl,_⟩ := cluster hs x hx w hg
  exact ⟨μ,hm,hμ,c,hl⟩

theorem weak [IsProbabilityMeasure μ] (hd : 1 < d) (hw : honors d w)
    (hμ : candidate d w μ) : Weak d μ := by
  intro f hf hf' ε hε
  by_contra h
  obtain ⟨s,x,hs,ha,hx,hg⟩ := pick hd hw h
  obtain ⟨ν,hν,t,c,_,hb,hl,hf''⟩ := cluster hs x hx w hg
  have he := candidate_unique hμ (ν := ν) ⟨hb,c,hl⟩
  subst ν
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (hf'' f hf hf') ε hε).exists
  rw [Real.dist_eq] at hn
  exact (not_lt.mpr hn.le) (ha (t n))

theorem exists_weak (hd : 1 < d) (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ Weak d μ := by
  obtain ⟨w,hw⟩ := typical hd hs
  obtain ⟨μ,hm,hμ⟩ := exists_candidate hd hw
  exact ⟨μ,hm,weak hd hw hμ⟩

end SpectralEdge.ESD
end
