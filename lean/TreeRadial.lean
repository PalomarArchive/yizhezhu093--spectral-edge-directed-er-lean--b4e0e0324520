module

public import TreeDegree
public import TreeLimit
public import TreeData
public import JointSupport

/-! ## The canonical regularized radial average on the directed Poisson tree -/

@[expose] public section

noncomputable section
namespace SpectralEdge.TreeSpace
open MeasureTheory ProbabilityTheory Joint Filter Topology
variable {d r u η : ℝ} {μ : Measure ℂ}

theorem recursion (hd : 1 < d) (hr : 0 < r) (he : 0 < η) :
    ∀ᵐ ω ∂law d, limit r η ω =
      Star.msg r (branchSum η (limit r η) false ω) (branchSum η (limit r η) true ω) := by
  filter_upwards [good_ae hd] with ω hω
  obtain ⟨K, hK, h⟩ := hω
  exact limit_eq hr he hK h

def regular (d r η : ℝ) : ℝ :=
  ∫ ω, Star.pair r (branchSum η (limit r η) false ω) (branchSum η (limit r η) true ω) ∂law d

def star (hd : 1 < d) (hr : 0 < r) (hu : 0 < u) (he : 0 < η) : Data d η (r,u) :=
  coupled (zero_lt_one.trans hd).le he (limit r η) (limit u η)
    (limit_meas r η) (limit_meas u η) (fun ω => (limit_bounds hr he ω).1)
    (fun ω => (limit_bounds hu he ω).1) (recursion hd hr he) (recursion hd hu he)

theorem pair_mean (hd : 1 < d) (hr : 0 < r) (hu : 0 < u) (he : 0 < η) (i : Bool) :
    let A := star hd hr hu he
    (∫ ω, A.val i ω ∂A.P) = regular d (coord i (r,u)) η := by
  cases i
  · exact mean_false (zero_lt_one.trans hd).le he (limit r η) (limit u η)
      (limit_meas r η) (limit_meas u η) (fun ω => (limit_bounds hr he ω).1)
      (fun ω => (limit_bounds hu he ω).1) (recursion hd hr he) (recursion hd hu he)
  · exact mean_true (zero_lt_one.trans hd).le he (limit r η) (limit u η)
      (limit_meas r η) (limit_meas u η) (fun ω => (limit_bounds hr he ω).1)
      (fun ω => (limit_bounds hu he ω).1) (recursion hd hr he) (recursion hd hu he)

def radiusData (hd : 1 < d) (hr : 0 < r) (hu : 0 < u) :
    Paper.AtRadius d r (regular d r) where
  sample _ he := (star hd hr hu he).sample false
  law _ he := (star hd hr hu he).root false (pair_mean hd hr hu he false)

/-- Section 6.6 on the actual tree. No input about a fixed point or a limit is needed. -/
theorem moments (hd : 1 < d) (hr : 0 < r) (hs : r < Real.sqrt d) :
    ∃ α ρ B : ℝ, 0 < α ∧ α < 1 ∧ 0 < ρ ∧ 0 < B ∧
      ∀ η : ℝ, ∀ he : 0 < η, η < ρ →
       ((star hd hr hr he).sample false).xMoment α ≤ B ∧
       ((star hd hr hr he).sample false).pairMoment α ≤ B :=
  Paper.small_positive_moment hd (sq_pos_of_pos hr) ((Real.lt_sqrt hr.le).mp hs)
    (radiusData hd hr hr).sample (radiusData hd hr hr).law

/-- Strict increase wherever both limits exist; no reference to an external measure. -/
theorem growth {F G : ℝ} (hd : 1 < d) (hr : 0 < r) (hru : r < u)
    (hs : r < Real.sqrt d)
    (hf : Tendsto (regular d r) (𝓝[>] 0) (𝓝 F))
    (hg : Tendsto (regular d u) (𝓝[>] 0) (𝓝 G)) : F < G := by
  have hu := hr.trans hru
  have hsd := (Real.lt_sqrt hr.le).mp hs
  let A := radiusData hd hr hu
  obtain ⟨α, ρ, B, ha, ha', hρ, hb⟩ := A.moment hd hr hsd
  refine LocalCompare.strict (B := B) hr hru hf hg (A.below_one hd hr hsd hf) ha ha' hρ ?_
  intro η he hη t ht ht'
  have hm := hb η he hη
  rw [Paper.AtRadius.negative, dif_pos he] at hm
  exact (star hd hr hu he).gain false true he hr hu ht ht' ha ha'
    (pair_mean hd hr hu he false) (pair_mean hd hr hu he true) hm

def representation (hd : 1 < d) (hr : Radial.rotational μ)
    (hc : ∀ x : ℝ, 0 < x → ContinuousAt (Radial.cdf μ) x →
      Tendsto (regular d x) (𝓝[>] 0) (𝓝 (Radial.cdf μ x))) : Representation d μ where
  rotational := hr
  reg := regular d
  convergence := hc
  star _ _ h₁ h₂ _ he := star hd h₁ h₂ he
  mean _ _ h₁ h₂ _ he i := pair_mean hd h₁ h₂ he i

theorem disk [IsProbabilityMeasure μ] (hd : 1 < d) (hr : Radial.rotational μ)
    (hc : ∀ x : ℝ, 0 < x → ContinuousAt (Radial.cdf μ) x →
      Tendsto (regular d x) (𝓝[>] 0) (𝓝 (Radial.cdf μ x))) :
    {z : ℂ | Radial.supported μ z} = Metric.closedBall 0 (Real.sqrt d) :=
  (representation hd hr hc).support hd
end SpectralEdge.TreeSpace
end
