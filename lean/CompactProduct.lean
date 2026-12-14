module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! ## Weak convergence of two independent copies on a compact space -/

@[expose] public section

namespace SpectralEdge.CompactProduct
open MeasureTheory Filter Topology
noncomputable section

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [CompactSpace K]

lemma continuous_average {T : Type*} [TopologicalSpace T]
    (f : T → K → ℝ) (hf : Continuous (Function.uncurry f))
    (μ : T → ProbabilityMeasure K) (hμ : Continuous μ) :
    Continuous (fun t => ∫ x, f t x ∂(μ t : Measure K)) := by
  let F : C(T, C(K,ℝ)) := ContinuousMap.curry ⟨_,hf⟩
  rw [continuous_iff_continuousAt]
  intro t
  let H := fun u => ∫ x, f t x ∂(μ u : Measure K)
  have hh : Continuous H :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact (F t))).comp hμ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have he := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp (hh.tendsto t) _ he,
    Metric.tendsto_nhds.mp (F.continuous.tendsto t) _ he] with u hu hu'
  apply (dist_triangle _ (H u) _).trans_lt
  refine (add_lt_add ?_ hu).trans_eq (add_halves ε)
  rw [dist_eq_norm] at hu' ⊢
  have hi (v : T) : Integrable (f v) (μ u) :=
    (F v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold H
  rw [← integral_sub (hi u) (hi t)]
  have h := norm_integral_le_of_norm_le_const (μ := (μ u : Measure K))
    (f := fun x => f u x - f t x) (C := ‖F u - F t‖)
    (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (F u - F t) x)
  rw [probReal_univ, mul_one] at h
  exact h.trans_lt hu'

def iid (μ : ProbabilityMeasure K) : ProbabilityMeasure (K × K) :=
  ⟨(μ : Measure K).prod μ, inferInstance⟩

theorem continuous_iid [SecondCountableTopology K] : Continuous (iid (K := K)) := by
  rw [continuous_iff_continuousAt]
  intro μ
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let H (ν : ProbabilityMeasure K) (x : K) := ∫ y, f (x,y) ∂(ν : Measure K)
  have hh : Continuous (Function.uncurry H) :=
    continuous_average (fun t : ProbabilityMeasure K × K => fun y => f (t.2,y))
      (f.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      Prod.fst continuous_fst
  have hc := continuous_average H hh id continuous_id
  have he (ν : ProbabilityMeasure K) :
      (∫ p, f p ∂(iid ν : Measure (K × K))) = ∫ x, H ν x ∂(ν : Measure K) :=
    integral_prod f (f.integrable _)
  simp only [he]
  exact hc.tendsto μ

end
end SpectralEdge.CompactProduct
