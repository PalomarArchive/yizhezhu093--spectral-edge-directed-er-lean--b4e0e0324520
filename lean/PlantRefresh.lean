module

public import PlantDefs

/-! # Conditional estimates by refreshing one array -/

@[expose] public section

namespace SpectralEdge.Plant
open MeasureTheory Finset Function
noncomputable section

variable {n : ℕ} (μ : Index n → Measure (Fin n → Bool)) [∀ i, IsProbabilityMeasure (μ i)]

private theorem atom (x : Grid n) : (Measure.pi μ).real {x} = ∏ i, (μ i).real {x i} := by
  rw [Measure.real,← Set.univ_pi_singleton x, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem refresh_mass (i : Index n) (x : Grid n) (y : Fin n → Bool) :
    (Measure.pi μ).real {update x i y} * (μ i).real {x i} =
      (Measure.pi μ).real {x} * (μ i).real {y} := by
  rw [atom,atom,← prod_erase_mul _ _ (mem_univ i),update_self,
    ← prod_erase_mul univ (fun a => (μ a).real {x a}) (mem_univ i)]
  have hp : (∏ a ∈ univ.erase i, (μ a).real {update x i y a}) =
      ∏ a ∈ univ.erase i, (μ a).real {x a} :=
    prod_congr rfl fun a ha => by rw [update_of_ne (mem_erase.mp ha).1]
  rw [hp,mul_right_comm]

theorem refresh (i : Index n) (f : Grid n → ℝ) :
    (∫ x, ∫ y, f (update x i y) ∂μ i ∂Measure.pi μ) = ∫ x, f x ∂Measure.pi μ := by
  let flip (p : Grid n × (Fin n → Bool)) := (update p.1 i p.2, p.1 i)
  have hv : Involutive flip := by rintro ⟨x,y⟩; simp [flip]
  let F (p : Grid n × (Fin n → Bool)) :=
    (Measure.pi μ).real {p.1} * (μ i).real {p.2} * f p.1
  have h := Equiv.sum_comp (Involutive.toPerm _ hv) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite]
  simp_rw [integral_fintype Integrable.of_finite,smul_eq_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    change _ = (Measure.pi μ).real {update x i y} * (μ i).real {x i} * f (update x i y)
    rw [refresh_mass,mul_assoc]
  · refine sum_congr rfl fun x _ => ?_
    have hu : (∑ y, (μ i).real {y}) = 1 := by simp
    simp only [F,← sum_mul,← mul_sum,hu,mul_one]

/-- The event E is known before exposing array i. -/
theorem conditional (i : Index n) (E A : Set (Grid n)) {δ : ℝ}
    (he : ∀ x y, update x i y ∈ E ↔ x ∈ E)
    (ha : ∀ x ∈ E, (μ i).real {y | update x i y ∈ A} ≤ δ) :
    (Measure.pi μ).real (E ∩ A) ≤ δ * (Measure.pi μ).real E := by
  rw [← integral_indicator_one (Set.to_countable _).measurableSet,
    ← refresh μ i, ← integral_indicator_one (Set.to_countable _).measurableSet,
    ← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro x
  by_cases hx : x ∈ E
  · have h : (fun y => (E ∩ A).indicator (1 : Grid n → ℝ) (update x i y)) =
        {y | update x i y ∈ A}.indicator 1 := by
      funext y
      have hxy : update x i y ∈ E ∩ A ↔ update x i y ∈ A :=
        (Set.mem_inter_iff _ _ _).trans (and_iff_right ((he _ _).mpr hx))
      by_cases hh : update x i y ∈ A
      · rw [Set.indicator_of_mem (hxy.mpr hh),
          Set.indicator_of_mem (show y ∈ {y | update x i y ∈ A} from hh)]
        rfl
      · rw [Set.indicator_of_notMem (mt hxy.mp hh),
          Set.indicator_of_notMem (show y ∉ {y | update x i y ∈ A} from hh)]
    change (∫ y, (E ∩ A).indicator 1 (update x i y) ∂μ i) ≤ δ * E.indicator 1 x
    rw [h,integral_indicator_one (Set.to_countable _).measurableSet,
      Set.indicator_of_mem hx,Pi.one_apply,mul_one]
    exact ha x hx
  · simp [Set.indicator,he,hx]

end
end SpectralEdge.Plant
