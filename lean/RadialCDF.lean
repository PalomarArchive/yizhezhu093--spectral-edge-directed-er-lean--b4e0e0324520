module

public import RadialCircle
public import EnvelopeLimit
public import ActualUpper
public import Manuscript

/-! # Identification of the tree radial law at every continuity radius -/

@[expose] public section

namespace SpectralEdge.Manuscript
open MeasureTheory Metric Filter Set LogKernel TreeSpace Radial
open scoped Topology
noncomputable section

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
  {R d a b r : ℝ} {f : ℝ → ℝ → ℝ}

/-- The secant slope of the angular average with respect to log radius
lies between the two radial masses. Both inequalities allow an atom on
either bounding circle. -/
theorem clipped_secant (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (ha : 0 < a) (hab : a < b) :
    cdf μ a ≤ (clipped b μ 0 - clipped a μ 0) / (Real.log b - Real.log a) ∧
    (clipped b μ 0 - clipped a μ 0) / (Real.log b - Real.log a) ≤ cdf μ b := by
  let D := Real.log b - Real.log a
  have hp : 0 < D := sub_pos.mpr (Real.log_lt_log ha hab)
  let h (x : ℝ) (v : ℂ) := Real.log (max x ‖(0:ℂ)-v‖)
  let q (x : ℝ) := (closedBall (0:ℂ) x).indicator (fun _ => D)
  have hi (x : ℝ) : Integrable (q x) μ :=
    (integrable_const _).indicator measurableSet_closedBall
  have hj (x : ℝ) : (∫ v, q x v ∂μ) = cdf μ x * D := by
    unfold q
    rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul]
    rfl
  have h1 (v : ℂ) : q a v ≤ h b v - h a v := by
    simp only [q,h,Set.indicator,mem_closedBall,dist_zero_right,zero_sub,norm_neg]
    split
    next hv => rw [max_eq_left (hv.trans hab.le),max_eq_left hv]
    exact sub_nonneg.mpr (Real.log_le_log (ha.trans_le (le_max_left _ _))
      (max_le_max hab.le le_rfl))
  have h2 (v : ℂ) : h b v - h a v ≤ q b v := by
    simp only [q,h,Set.indicator,mem_closedBall,dist_zero_right,zero_sub,norm_neg]
    split
    next hv =>
      rw [max_eq_left hv]
      exact sub_le_sub_left (Real.log_le_log ha (le_max_left _ _)) _
    next hv =>
      have hv' := not_le.mp hv
      rw [max_eq_right hv'.le,max_eq_right (hab.trans hv').le,sub_self]
  have hi' : Integrable (fun v => h b v - h a v) μ :=
    (clip_integrable hμ (ha.trans hab) 0).sub (clip_integrable hμ ha 0)
  have hl := integral_mono (hi a) hi' h1
  have hu := integral_mono hi' (hi b) h2
  unfold h at hl hu
  rw [hj,integral_sub (clip_integrable hμ (ha.trans hab) 0) (clip_integrable hμ ha 0)] at hl
  rw [hj,integral_sub (clip_integrable hμ (ha.trans hab) 0) (clip_integrable hμ ha 0)] at hu
  exact ⟨(le_div_iff₀ hp).mpr hl,(div_le_iff₀ hp).mpr hu⟩

private theorem pair (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Tendsto (f ‖z‖) (𝓝[>] 0) (𝓝 (Hole.L μ z)))
    (ha : 0 < a) (hab : a < b) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧
      Tendsto (fun η => (f v η - f u η) / (Real.log v - Real.log u))
        (𝓝[>] 0) (𝓝 ((clipped v μ 0 - clipped u μ 0) / (Real.log v - Real.log u))) := by
  obtain ⟨m,h₁,h₂⟩ := exists_between hab
  obtain ⟨u,hu,tu⟩ := RadialCircle.dense hμ h ha h₁
  obtain ⟨v,hv,tv⟩ := RadialCircle.dense hμ h (ha.trans h₁) h₂
  exact ⟨u,v,hu.1,hu.2.trans hv.1,hv.2,(tv.sub tu).div_const _⟩

/-- Convergence of the regularized potentials off a planar null set
is enough to identify the derivative at every continuity radius. -/
theorem cdf_of_potentials (hd : 1 < d) (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R)
    (h : ∀ᵐ z : ℂ ∂volume, Tendsto (f ‖z‖) (𝓝[>] 0) (𝓝 (Hole.L μ z)))
    (hf : LocalRadial.TreeDerivative d f) : RadialLimit d μ := by
  intro x hx hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc ε hε
  let t := min (x/2) (δ/2)
  have ht : 0 < t := by unfold t; positivity
  have hl : 0 < x-t := by linarith [show t ≤ x/2 from min_le_left _ _]
  have hu : t < δ := by linarith [show t ≤ δ/2 from min_le_right _ _]
  obtain ⟨a,b,ha,hab,hb,tab⟩ := pair hμ h hl (show x-t < x by linarith)
  obtain ⟨u,v,hx',huv,hv,tuv⟩ := pair hμ h hx (show x < x+t by linarith)
  have hpa := hl.trans ha
  have hpu := hx.trans hx'
  have hleft := (clipped_secant hμ hpa hab).1
  have hright := (clipped_secant hμ hpu huv).2
  have hac := hc' (show dist a x < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have hvc := hc' (show dist v x < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hac hvc
  filter_upwards [self_mem_nhdsWithin,
    tab.eventually_const_lt (show cdf μ x - ε < _ by exact lt_of_lt_of_le (by linarith) hleft),
    tuv.eventually_lt_const (show _ < cdf μ x + ε by exact lt_of_le_of_lt hright (by linarith))]
    with η hη lo hi
  change 0 < η at hη
  obtain ⟨c,hc,he⟩ := Secant.intermediate (F := fun y => f y η)
    (G := fun y => regular d y η) hpa hab (fun y hy => hf η hη y (hpa.trans_le hy.1))
  obtain ⟨e,he',heq⟩ := Secant.intermediate (F := fun y => f y η)
    (G := fun y => regular d y η) hpu huv (fun y hy => hf η hη y (hpu.trans_le hy.1))
  rw [he] at lo
  rw [heq] at hi
  have h1 := TreeSpace.mono hd hη (hpa.trans hc.1) (hc.2.trans hb).le
  have h2 := TreeSpace.mono hd hη hx (hx'.trans he'.1).le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem radial_limit (hd : 1 < d) (hw : ModelEdge.Weak d μ)
    (hs : ∀ᵐ z : ℂ ∂volume, ModelMoment.SmallLog d z) : RadialLimit d μ :=
  cdf_of_potentials hd (support_bound hw (ModelEdge.actual_upper hd))
    (Envelope.limit_ae hd hw (ModelEdge.actual_upper hd) hs)
    (Envelope.derivative (Neighborhood.trace_limit hd))

end
end SpectralEdge.Manuscript

/-! # Edge criterion on the actual directed Poisson tree -/
namespace SpectralEdge.Manuscript
open MeasureTheory ProbabilityTheory Filter Topology TreeSpace Radial
noncomputable section

variable {μ : Measure ℂ} {d r η : ℝ}

private def messageLaw (hd : 1 < d) (hr : 0 < r) (η : ℝ) (he : 0 < η) :
    Cavity.Law d (r^2) η (regular d r η) :=
  ((radiusData hd hr hr).law η he).law (sq_pos_of_pos hr)

/-- The probability in the scalar recursion is the tail probability
of the limit of the finite-depth tree recursions. -/
private theorem message_tail (hd : 1 < d) (hr : 0 < r) (he : 0 < η) (δ : ℝ) :
    (messageLaw hd hr η he).P.real {ω | δ ≤ (messageLaw hd hr η he).X ω} =
      (law d).real {ω | δ ≤ limit r η ω} := by
  have h := ((radiusData hd hr hr).sample η he).mark_law 0
  have hh : IdentDistrib (messageLaw hd hr η he).X (limit r η ∘ branch (false,0))
      (messageLaw hd hr η he).P (law d) := h
  have h' := hh.trans ((branch_law d (false,0)).comp (limit_meas r η))
  exact congrArg ENNReal.toReal (h'.measure_mem_eq (measurableSet_Ici (a := δ)))

/-- Theorem 7 in terms of the actual messages, with ordinary real
probabilities rather than a varying family of sample spaces. -/
theorem edge_criterion (hd : 1 < d) (hl : RadialLimit d μ) (hr : 0 < r)
    (hc : ContinuousAt (cdf μ) r) :
    cdf μ r = 1 ↔ ∀ δ : ℝ, 0 < δ →
      Tendsto (fun η => (law d).real {ω | δ ≤ limit r η ω}) (𝓝[>] 0) (𝓝 0) := by
  rw [Cavity.edge_criterion (zero_lt_one.trans hd) (sq_pos_of_pos hr)
    (messageLaw hd hr) (hl r hr hc)]
  constructor
  · intro h δ hδ
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin,h δ hδ ε hε] with η he hη
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,← message_tail hd hr he]
    exact hη he
  · intro h δ hδ ε hε
    filter_upwards [(h δ hδ).eventually_lt_const hε] with η hη he
    rw [message_tail hd hr he]
    exact hη

/-- Proposition 8, uniformly for all sufficiently small regularizations. -/
theorem noncollapse (hd : 1 < d) (hr : 0 < r) (hs : r < Real.sqrt d) :
    ∃ δ β η₀ : ℝ, 0 < δ ∧ 0 < β ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η < η₀ → β ≤ (law d).real {ω | δ ≤ limit r η ω} := by
  obtain ⟨δ,β,η₀,hδ,hβ,h₀,hlim⟩ :=
    Cavity.noncollapse hd (sq_pos_of_pos hr) ((Real.lt_sqrt hr.le).mp hs)
  refine ⟨δ,β,η₀,hδ,hβ,h₀,?_⟩
  intro η he hη
  rw [← message_tail hd hr he]
  exact hlim he hη _

end
end SpectralEdge.Manuscript
