module

public import Exchange
public import FlowStar
public import LocalLimit

@[expose] public section

noncomputable section
namespace SpectralEdge.Joint.Data
open MeasureTheory ProbabilityTheory Star JointCampbell Transport LocalCompare Real
variable {d η t α F G B : ℝ} {R : Vec} (A : Data d η R)

def vertex (i : Bool) (he : 0 < η) (hr : 0 < coord i R) (ω : A.Ω) :
    Optimal (A.N ω) η (coord i R) :=
  assignment he hr (he.trans_le (A.lowerU i ω)) (he.trans_le (A.lower i ω))
    (fun k => A.positive i k ω) (A.sum i ω)

theorem intVal (i : Bool) (he : 0 < η) (hr : 0 < coord i R) :
    Integrable (A.val i) A.P := by
  have hm : Measurable (A.val i) := measurable_const.div (measurable_const.add
    (((coord_meas i).comp A.mu).mul ((coord_meas i).comp A.mv)))
  refine (integrable_const (μ := A.P) (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, val, abs_of_pos (pair_pos hr (he.trans_le (A.lowerU i ω))
    (he.trans_le (A.lower i ω)))]
  exact (pair_lt hr (he.trans_le (A.lowerU i ω)) (he.trans_le (A.lower i ω))).le

theorem flux_zero (i j : Bool) (he : 0 < η) (hr : 0 < coord i R) (hu : 0 < coord j R)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (c : ∀ ω, Feasible (A.N ω))
    (hp : ∀ ω, (c ω).x (some 0) = (1-t) * (A.vertex j he hu ω).x (some 0) + t)
    (hq : ∀ ω, ∀ k : Fin (A.N ω), (c ω).x (some k.succ) =
      (1-t) * (A.vertex j he hu ω).x (some k.succ)) :
    Integrable (fun ω => (A.vertex i he hr ω).flux (c ω)) A.P ∧
    (∫ ω, (A.vertex i he hr ω).flux (c ω) ∂A.P) = 0 := by
  have eq (ω) : (A.vertex i he hr ω).flux (c ω) =
      A.pairFlux i j t ω + A.ordinaryFlux i j t ω := by
    have hx := Star.flux_eq (t := t) he hr (he.trans_le (A.lowerU i ω))
      (he.trans_le (A.lower i ω)) (fun k => A.positive i k ω) (A.sum i ω)
      hu (he.trans_le (A.lowerU j ω)) (he.trans_le (A.lower j ω))
      (fun k => A.positive j k ω) (A.sum j ω) (c ω) (hp ω) (hq ω)
    unfold vertex
    rw [hx]
    simp only [pairFlux, pairChange, ordinaryFlux, integrand, change, coord_msg, coord_sub, near]
  obtain ⟨ip, zp⟩ := A.pair_zero i j he hr hu ht ht'
  obtain ⟨io, zo⟩ := A.ordinary_zero i j he hr hu ht ht'
  simp_rw [eq]
  exact ⟨ip.add io, by rw [integral_add ip io, zp, zo, add_zero]⟩

theorem gain (i j : Bool) (he : 0 < η) (hr : 0 < coord i R) (hu : 0 < coord j R)
    (ht : 0 < t) (ht' : t < 1/2) (ha : 0 < α) (ha' : α < 1)
    (hf : (∫ ω, A.val i ω ∂A.P) = F) (hg : (∫ ω, A.val j ω ∂A.P) = G)
    (hB : (A.sample i).pairMoment α ≤ B) :
    t * (2*log (coord j R / coord i R)*(1-F) - (2*t + t^α/α*B)) ≤
      2*log (coord j R / coord i R)*(G-F) := by
  let a := A.vertex i he hr
  let b := A.vertex j he hu
  let c := fun ω => (a ω).toFeasible.trial t ht ht'
  have hp (ω) : (c ω).x (some 0) = (1-t) * (a ω).x (some 0) + t := by
    simp only [c, Feasible.trial, if_true]
  have hq (ω) := (a ω).trial_ordinary ht ht'
  have ht1 : t ≤ 1 := by linarith
  obtain ⟨iab, zab⟩ := A.flux_zero i j he hr hu (t := 0) le_rfl zero_le_one
    (fun ω => (b ω).toFeasible) (fun ω => by simp [b]) (fun ω k => by simp [b])
  obtain ⟨ibc, zbc⟩ := A.flux_zero j i he hu hr ht.le ht1 c hp hq
  obtain ⟨iac, zac⟩ := A.flux_zero i i he hr hr ht.le ht1 c hp hq
  have hm := ((A.sample i).pair_bound (sq_pos_of_pos hr) he ha ha').1
  exact LocalCompare.integrated (P := A.P) hr hu he ht ht' ha ha' a b iab zab ibc zbc iac zac
    hm hB (A.intVal i he hr) hf (A.intVal j he hu) hg

end SpectralEdge.Joint.Data
end
