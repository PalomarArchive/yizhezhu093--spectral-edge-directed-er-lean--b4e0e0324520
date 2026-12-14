module

public import PlantClip

/-! # Independent tags and row laws conditional on all tags -/

@[expose] public section

namespace SpectralEdge.Plant
open Bernoulli MeasureTheory Finset Heavy Unique
noncomputable section

variable {d D : ℝ} {n : ℕ}

def tags (D : ℝ) (n : ℕ) : Measure (Tag n) := Measure.pi (fun _ => coin D)

instance (D : ℝ) (n : ℕ) : IsProbabilityMeasure (tags D n) := by unfold tags; infer_instance

def rowLaw (A : Split d D n) (q : ℝ) (T : Finset (Fin n)) (tag : Tag n)
    (i : Index n) : Measure (Row n) :=
  if i.1 ∈ T then baseline q n else A.part (tag i)

instance (A : Split d D n) (q : ℝ) (T : Finset (Fin n)) (tag : Tag n) (i : Index n) :
    IsProbabilityMeasure (rowLaw A q T tag i) := by
  unfold rowLaw
  split <;> infer_instance

theorem row_heavy (A : Split d D n) (q : ℝ) {T : Finset (Fin n)} (tag : Tag n)
    {i : Fin n} (hi : i ∈ T) (b : Bool) : rowLaw A q T tag (i,b) = baseline q n :=
  if_pos hi

theorem row_accepted (A : Split d D n) (q : ℝ) {T V : Finset (Fin n)} {tag : Tag n}
    {i : Fin n} (hi : i ∈ accepted V tag) (hv : Disjoint V T) (b : Bool) (E : Set (Row n)) :
    (rowLaw A q T tag (i,b)).real E ≤ 2 * (baseline D n).real E := by
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hi
  have he : tag (i,b) = true := by cases b <;> assumption
  rw [rowLaw,if_neg (disjoint_left.mp hv h),he]
  exact A.dom E

def intensityAt (d q : ℝ) (T : Finset (Fin n)) (i : Index n) := if i.1 ∈ T then q else d

def gridLaw (d q : ℝ) (T : Finset (Fin n)) : Measure (Grid n) :=
  Measure.pi fun i => baseline (intensityAt d q T i) n

instance (d q : ℝ) (T : Finset (Fin n)) : IsProbabilityMeasure (gridLaw d q T) := by
  unfold gridLaw; infer_instance

theorem tags_atom (D : ℝ) (tag : Tag n) :
    (tags D n).real {tag} = ∏ i, (coin D).real {tag i} := by
  rw [Measure.real,tags,← Set.univ_pi_singleton tag,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem grid_atom (d q : ℝ) (T : Finset (Fin n)) (g : Grid n) :
    (gridLaw d q T).real {g} = ∏ i, (baseline (intensityAt d q T i) n).real {g i} := by
  rw [Measure.real,gridLaw,← Set.univ_pi_singleton g,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem mix_atom (A : Split d D n) (q : ℝ) (T : Finset (Fin n)) (g : Grid n) :
    (∫ tag, (Measure.pi (rowLaw A q T tag)).real {g} ∂tags D n) =
    (gridLaw d q T).real {g} := by
  let f (i : Index n) (b : Bool) :=
    (coin D).real {b} * (if i.1 ∈ T then baseline q n else A.part b).real {g i}
  have he (i) : (baseline (intensityAt d q T i) n).real {g i} = ∑ b, f i b := by
    by_cases hi : i.1 ∈ T
    · simp only [intensityAt,hi,if_true,f,Fintype.sum_bool,coin_true,coin_false]
      ring
    simp only [intensityAt,hi,if_false,f]
    exact (A.marginal _).symm
  rw [grid_atom,integral_fintype Integrable.of_finite]
  simp_rw [he]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun tag _ => ?_
  rw [smul_eq_mul,tags_atom,Measure.real,← Set.univ_pi_singleton g,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [f,prod_mul_distrib]
  rfl

theorem mix (A : Split d D n) (q : ℝ) (T : Finset (Fin n)) (f : Grid n → ℝ) :
    (∫ tag, ∫ g, f g ∂Measure.pi (rowLaw A q T tag) ∂tags D n) =
      ∫ g, f g ∂gridLaw d q T := by
  simp_rw [integral_fintype Integrable.of_finite,smul_eq_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  have h := mix_atom A q T g
  rw [integral_fintype Integrable.of_finite] at h
  simp only [smul_eq_mul] at h
  rw [← h,sum_mul]
  simp only [mul_assoc]

end
end SpectralEdge.Plant
