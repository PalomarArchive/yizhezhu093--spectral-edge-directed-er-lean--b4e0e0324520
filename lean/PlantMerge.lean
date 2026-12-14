module

public import PlantTags
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovering the original heavy model after randomized selection

Conditional on all the tags, the arrays of fresh row and column
entries are mutually independent. Marginalizing the tags restores
the ordinary law. No degree condition is imposed on the base.
-/

@[expose] public section

namespace SpectralEdge.Plant
open Bernoulli MeasureTheory Finset Heavy Unique
noncomputable section

variable {d D : ℝ} {n : ℕ}

private theorem rectangle (B : Heavy.Index n → ℝ) (G : Index n → Fin n → ℝ) :
    (∏ e, B e) * (∏ i, ∏ j, G i j) =
    ∏ e, B e * (G (e.2,true) e.1 * G (e.1,false) e.2) := by
  simp only [prod_mul_distrib,Fintype.prod_prod_type,Fintype.prod_bool]
  rw [prod_comm (f := fun i j : Fin n => G (i,true) j)]

private theorem grid_tensor (d q : ℝ) (T : Finset (Fin n)) (G : Index n → Fin n → Bool → ℝ) :
    (∫ g, ∏ i, ∏ j, G i j (g i j) ∂gridLaw d q T) =
      ∏ i, ∏ j, ∑ b, atom (intensityAt d q T i) n b * G i j b := by
  rw [integral_fintype Integrable.of_finite]
  have he (i : Index n) := avg_product (a := fun _ => intensityAt d q T i) (g := G i)
  simp_rw [← he]
  unfold avg
  rw [Fintype.prod_sum]
  simp only [smul_eq_mul,grid_atom,baseline_atom,prod_mul_distrib]

private theorem merged_tensor (d q : ℝ) (T V C : Finset (Fin n))
    (hd : Disjoint (V ∪ T) C) (f : Heavy.Index n → Bool → ℝ) :
    (∫ base, ∫ g, ∏ e, f e (merge C (V ∪ T) base g e) ∂gridLaw d q T ∂fixed d q T) =
    ∫ ω, ∏ e, f e (ω e) ∂fixed d q T := by
  let A := V ∪ T
  let B (e : Heavy.Index n) (b : Bool) :=
    if e.1 ∈ A ∧ e.2 ∈ C ∨ e.2 ∈ A ∧ e.1 ∈ C then 1 else f e b
  let G (i : Index n) (j : Fin n) (b : Bool) :=
    if i.1 ∈ A ∧ j ∈ C then f (if i.2 then (j,i.1) else (i.1,j)) b else 1
  have h₀ {i : Fin n} (h : i ∈ C) : i ∉ A := disjoint_right.mp hd h
  have h₁ {i : Fin n} (h : i ∈ C) : i ∉ T :=
    fun he => h₀ h (mem_union_right _ he)
  have he (base : Ω n) (g : Grid n) :
      (∏ e, f e (merge C (V ∪ T) base g e)) =
      (∏ e, B e (base e)) * (∏ i, ∏ j, G i j (g i j)) := by
    change (∏ e, f e (merge C A base g e)) = _
    rw [rectangle (fun e => B e (base e)) (fun i j => G i j (g i j))]
    apply prod_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i ∈ A ∧ j ∈ C
    · simp [B,G,merge,h.1,h.2,h₀ h.2]
    by_cases h' : j ∈ A ∧ i ∈ C
    · simp [B,G,merge,h'.1,h'.2,h₀ h'.2]
    simp only [B,G,merge,h,h',false_or,if_false,mul_one]
  simp_rw [he,integral_const_mul,grid_tensor]
  rw [integral_mul_const,tensor,tensor,rectangle]
  apply prod_congr rfl
  rintro ⟨i,j⟩ _
  by_cases h : i ∈ A ∧ j ∈ C
  · simp [B,G,h.1,h.2,h₀ h.2,atom_true,atom_false,rate,intensityAt,h₁ h.2]
  by_cases h' : j ∈ A ∧ i ∈ C
  · simp [B,G,h'.1,h'.2,h₀ h'.2,atom_true,atom_false,rate,intensityAt,h₁ h'.2]
  simp only [B,G,h,h',false_or,if_false,mul_one,atom_sum]

theorem merged_expected (A : Split d D n) (q : ℝ) (T V C : Finset (Fin n))
    (hd : Disjoint (V ∪ T) C) (f : Ω n → ℝ) :
    (∫ tag, ∫ base, ∫ g, f (merge C (V ∪ T) base g)
      ∂Measure.pi (rowLaw A q T tag) ∂fixed d q T ∂tags D n) =
      ∫ ω, f ω ∂fixed d q T := by
  rw [integral_integral_swap (by exact Integrable.of_finite)]
  simp_rw [mix]
  let φ (σ : Ω n) (e : Heavy.Index n) (b : Bool) := if b = σ e then (1:ℝ) else 0
  have he (ω : Ω n) : f ω = ∑ σ, f σ * ∏ e, φ σ e (ω e) := by
    rw [sum_eq_single_of_mem ω (mem_univ _)]
    · simp [φ]
    intro σ _ hs
    obtain ⟨e,h⟩ := Function.ne_iff.mp hs
    rw [prod_eq_zero (mem_univ e) (if_neg (Ne.symm h) : φ σ e (ω e) = 0),mul_zero]
  have hf {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (P : Measure X) [IsProbabilityMeasure P] (g : Ω n → X → ℝ) :
      (∫ x, ∑ σ, g σ x ∂P) = ∑ σ, ∫ x, g σ x ∂P :=
    integral_finsetSum _ fun _ _ => Integrable.of_finite
  rw [funext he]
  simp_rw [hf,integral_const_mul,merged_tensor d q T V C hd]

theorem merged (A : Split d D n) (q : ℝ) (T V C : Finset (Fin n))
    (hd : Disjoint (V ∪ T) C) (E : Set (Ω n)) :
    (∫ tag, ∫ base, (Measure.pi (rowLaw A q T tag)).real
      {g | merge C (V ∪ T) base g ∈ E} ∂fixed d q T ∂tags D n) =
      (fixed d q T).real E := by
  classical
  have h := merged_expected A q T V C hd (E.indicator fun _ => (1:ℝ))
  have hf (base : Ω n) (g : Grid n) :
      E.indicator (fun _ => (1:ℝ)) (merge C (V ∪ T) base g) =
      {g | merge C (V ∪ T) base g ∈ E}.indicator (fun _ => (1:ℝ)) g := by
    simp [Set.indicator]
  have hi {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (P : Measure X) [IsProbabilityMeasure P] (R : Set X) :
      (∫ x, R.indicator (fun _ => (1:ℝ)) x ∂P) = P.real R :=
    integral_indicator_one (Set.Finite.measurableSet (Set.toFinite R))
  simp_rw [hf,hi] at h
  exact h


end
end SpectralEdge.Plant
