module

public import HeavyLaw

/-! # Independent row tests in a matrix with planted vertices -/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → Bool

def hits (S : Finset (Fin n)) (σ : Row n) := (S.filter fun j => σ j = true).card

def rows (C S : Finset (Fin n)) (ω : Ω n) : Finset (Fin n) :=
  (C ∪ S).filter fun i => hits S (fun j => ω (i,j)) = if i ∈ S then 0 else 1

def threshold (n k : ℕ) := (k:ℝ) / (log ((n:ℝ) / k))^2

def good (C : Finset (Fin n)) (r : ℕ) (κ : ℝ) (ω : Ω n) : Prop :=
  ∀ S : Finset (Fin n), r ≤ S.card → (S.card : ℝ) ≤ κ*n →
    threshold n S.card ≤ (rows C S ω).card

def anchored (C T : Finset (Fin n)) (κ : ℝ) (ω : Ω n) : Prop :=
  ∀ h ∈ T, ∀ S : Finset (Fin n), h ∈ S → (S.card : ℝ) ≤ κ*n →
    ∃ i ∈ rows C S ω, i ≠ h

def mass (a : Fin n → ℝ) (σ : Row n) := ∏ j, atom (a j) n (σ j)

def avg (a : Fin n → ℝ) (f : Row n → ℝ) := ∑ σ, mass a σ * f σ

def load (a : Fin n → ℝ) (S : Finset (Fin n)) := ∑ j ∈ S, prob (a j) n

theorem mass_nonneg (a : Fin n → ℝ) (σ : Row n) : 0 ≤ mass a σ :=
  prod_nonneg fun _ _ => measureReal_nonneg

theorem row_product (d q : ℝ) (T : Finset (Fin n)) (g : Fin n → Row n → ℝ) :
    (∫ ω, ∏ i, g i (fun j => ω (i,j)) ∂fixed d q T) =
      ∏ i, avg (fun j => rate d q T (i,j)) (g i) := by
  rw [integral_fintype Integrable.of_finite]
  unfold avg
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ ?_
  intro ω
  rw [smul_eq_mul, atom_fixed, Fintype.prod_prod_type, prod_mul_distrib]
  rfl

theorem avg_product (a : Fin n → ℝ) (g : Fin n → Bool → ℝ) :
    avg a (fun σ => ∏ j, g j (σ j)) = ∏ j, ∑ b, atom (a j) n b * g j b := by
  rw [avg,Fintype.prod_sum]
  simp only [mass,prod_mul_distrib]

theorem avg_const (a : Fin n → ℝ) : (∑ σ, mass a σ) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum]
  simp_rw [Heavy.atom_sum]
  exact prod_const_one

private theorem prob_no_hit (a : Fin n → ℝ) (S : Finset (Fin n)) :
    avg a (fun σ => if hits S σ = 0 then 1 else 0) =
      ∏ j ∈ S, (1-prob (a j) n) := by
  let g (j : Fin n) (b : Bool) : ℝ := if j ∈ S ∧ b = true then 0 else 1
  have he (σ : Row n) : (if hits S σ = 0 then (1:ℝ) else 0) = ∏ j, g j (σ j) := by
    by_cases h : ∃ j ∈ S, σ j = true
    · obtain ⟨j,hj,hb⟩ := h
      have hp : 0 < hits S σ := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hb⟩⟩
      rw [if_neg hp.ne',prod_eq_zero (mem_univ j) (by simp [g,hj,hb])]
    · have hh : hits S σ = 0 := by
        rw [hits,card_eq_zero]
        ext j
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun he => h ⟨j,he⟩
      rw [if_pos hh]
      exact (prod_eq_one fun j _ => if_neg (fun e => h ⟨j,e⟩)).symm
  simp_rw [he]
  rw [avg_product]
  conv_rhs => rw [← show univ.filter (fun j => j ∈ S) = S by ext; simp, prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ S <;> simp [g,hj,atom_true,atom_false]

private theorem prod_lower (a : Fin n → ℝ) (S : Finset (Fin n)) :
    1-load a S ≤ ∏ j ∈ S, (1-prob (a j) n) := by
  induction S using Finset.induction_on with
  | empty => simp [load]
  | @insert j S hj ih =>
    have hp := prob_nonneg (a j) n
    have hS : 0 ≤ load a S := sum_nonneg fun _ _ => prob_nonneg _ _
    rw [prod_insert hj]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (prob_le _ _)))
    rw [show load a (insert j S) = prob (a j) n + load a S from sum_insert hj]
    nlinarith

theorem zero_hit (a : Fin n → ℝ) (S : Finset (Fin n)) :
    1-load a S ≤ avg a (fun σ => if hits S σ = 0 then 1 else 0) :=
  (prod_lower a S).trans_eq (prob_no_hit a S).symm


private def single (S : Finset (Fin n)) (j : Fin n) (σ : Row n) : ℝ :=
  if σ j = true ∧ ∀ k ∈ S.erase j, σ k ≠ true then 1 else 0

private theorem prob_single (a : Fin n → ℝ) (S : Finset (Fin n)) (j : Fin n) :
    avg a (single S j) = prob (a j) n * ∏ k ∈ S.erase j, (1-prob (a k) n) := by
  let g (k : Fin n) (b : Bool) : ℝ :=
    if k = j then (if b then 1 else 0) else if k ∈ S ∧ b = true then 0 else 1
  have he (σ : Row n) : single S j σ = ∏ k, g k (σ k) := by
    rw [single]
    split
    next h =>
      symm
      apply prod_eq_one
      intro k _
      by_cases hk : k = j
      · simp [g,hk,h.1]
      rw [show g k (σ k) = _ from rfl]
      exact (if_neg hk).trans (if_neg (fun e => h.2 k (mem_erase.mpr ⟨hk,e.1⟩) e.2))
    next h =>
      by_cases hj : σ j = true
      · have hn : ¬∀ k ∈ S.erase j, σ k ≠ true := fun hh => h ⟨hj,hh⟩
        push_neg at hn
        obtain ⟨k,hk,hb⟩ := hn
        obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
        exact (prod_eq_zero (mem_univ k) (by simp [g,h₁,h₂,hb])).symm
      · exact (prod_eq_zero (mem_univ j) (by simp [g,hj])).symm
  rw [show single S j = _ from funext he,avg_product,← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · simp [g,atom_true]
  · have hu : (univ.erase j).filter (fun k => k ∈ S) = S.erase j := by ext; simp
    rw [← hu,prod_filter]
    apply prod_congr rfl
    intro k hk
    have hn := (mem_erase.mp hk).1
    by_cases hs : k ∈ S <;> simp [g,hn,hs,atom_true,atom_false]

private theorem singles_le (S : Finset (Fin n)) (σ : Row n) :
    (∑ j ∈ S, single S j σ) ≤ if hits S σ = 1 then 1 else 0 := by
  by_cases h : ∃ j ∈ S, σ j = true ∧ ∀ k ∈ S.erase j, σ k ≠ true
  · obtain ⟨j,hj,hb,hu⟩ := h
    have he : S.filter (fun k => σ k = true) = {j} := by
      ext k
      by_cases hk : k=j
      · simp [hk,hb,hj]
      simp [hk]
      exact fun hs => Bool.eq_false_iff.mpr (hu k (mem_erase.mpr ⟨hk,hs⟩))
    rw [sum_eq_single_of_mem j hj, hits,he,card_singleton, if_pos rfl]
    · exact le_of_eq (if_pos ⟨hb,hu⟩)
    · intro k hk hn
      exact if_neg fun e => hu k (mem_erase.mpr ⟨hn,hk⟩) e.1
  · rw [sum_eq_zero (f := fun j => single S j σ) (fun j hj => if_neg fun e => h ⟨j,hj,e⟩)]
    split <;> norm_num

theorem one_hit (a : Fin n → ℝ) (S : Finset (Fin n)) :
    load a S * (1-load a S) ≤ avg a (fun σ => if hits S σ = 1 then 1 else 0) := by
  have hf (j : Fin n) : prob (a j) n * (1-load a S) ≤ avg a (single S j) := by
    rw [prob_single]
    have ht : load a (S.erase j) ≤ load a S :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => prob_nonneg _ _)
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_left ht _).trans (prod_lower a _))
      (prob_nonneg _ _)
  have hg := sum_le_sum (s := S) (fun j _ => hf j)
  rw [← sum_mul] at hg
  refine hg.trans ?_
  simp only [avg]
  rw [sum_comm]
  apply sum_le_sum
  intro σ _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (singles_le _ _) (mass_nonneg _ _)

end
end SpectralEdge.Unique
