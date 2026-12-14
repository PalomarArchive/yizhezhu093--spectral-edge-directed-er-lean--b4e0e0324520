module

public import UniqueRows

/-!
# Exponential moments of row and column degrees

The argument does not require identically distributed entries. A
simultaneous transposition preserves the set of planted indices.
-/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n : ℕ} {d q : ℝ}
def trans (ω : Ω n) (e : Index n) := ω e.swap

def charge (ω : Ω n) : ℝ :=
  ∑ j : Fin n, exp (1 + (∑ i : Fin n, if ω (i,j) then (1:ℝ) else 0))

def scoreRow (σ : Row n) := exp (1 + (∑ j : Fin n, if σ j then (1:ℝ) else 0))

def rowValue (i : Fin n) (ω : Ω n) := scoreRow (fun j => ω (i,j))

theorem trans_trans (ω : Ω n) : trans (trans ω) = ω := by ext i; simp [trans]

theorem trans_atom (d q : ℝ) (T : Finset (Fin n)) (ω : Ω n) :
    (fixed d q T).real {trans ω} = (fixed d q T).real {ω} := by
  rw [atom_fixed,atom_fixed]
  refine Fintype.prod_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨i,j⟩
  simp [trans,rate,or_comm]

theorem trans_integral (d q : ℝ) (T : Finset (Fin n)) (f : Ω n → ℝ) :
    (∫ ω, f (trans ω) ∂fixed d q T) = ∫ ω, f ω ∂fixed d q T := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  exact Fintype.sum_equiv (Function.Involutive.toPerm trans trans_trans) _ _ fun ω =>
    congrArg (fun x => x • f (trans ω)) (trans_atom d q T ω).symm

theorem trans_event (d q : ℝ) (T : Finset (Fin n)) (E : Set (Ω n)) :
    (fixed d q T).real (trans ⁻¹' E) = (fixed d q T).real E := by
  rw [← integral_indicator_one (Set.to_countable _).measurableSet,
    ← integral_indicator_one (Set.to_countable _).measurableSet,
    ← trans_integral d q T (E.indicator 1)]
  rfl

theorem singleRow (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (f : Row n → ℝ) :
    (∫ ω, f (fun j => ω (i,j)) ∂fixed d q T) =
      avg (fun j => rate d q T (i,j)) f := by
  let g (u : Fin n) (σ : Row n) := if u=i then f σ else 1
  have h (ω : Ω n) : (∏ u, g u (fun j => ω (u,j))) = f (fun j => ω (i,j)) := by
    simp [g]
  simp_rw [← h]
  rw [row_product,prod_eq_single i]
  · simp [show g i = f by funext; simp [g]]
  · intro u _ hu
    simp only [avg,g,hu,if_false,mul_one,avg_const]
  · simp

theorem row_independent (d q : ℝ) (T : Finset (Fin n)) {i k : Fin n} (hi : i ≠ k)
    (f g : Row n → ℝ) :
    (∫ ω, f (fun j => ω (i,j)) * g (fun j => ω (k,j)) ∂fixed d q T) =
      (∫ ω, f (fun j => ω (i,j)) ∂fixed d q T) * (∫ ω, g (fun j => ω (k,j)) ∂fixed d q T) := by
  let X (u : Fin n) (σ : Row n) :=
    (if u=i then f σ else 1) * (if u=k then g σ else 1)
  have h (ω : Ω n) : (∏ u, X u (fun j => ω (u,j))) =
      f (fun j => ω (i,j)) * g (fun j => ω (k,j)) := by
    simp only [X,prod_mul_distrib]
    simp
  simp_rw [← h]
  rw [row_product, singleRow, singleRow,← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single k]
  · rw [show X i = f by funext; simp [X,hi],show X k = g by funext; simp [X,hi.symm]]
  · intro u hu hk
    simp only [avg,X,(mem_erase.mp hu).1,hk,if_false,mul_one,avg_const]
  · simp [hi.symm]

theorem row_mgf (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (r : ℕ) :
    (∫ ω, rowValue i ω ^ r ∂fixed d q T) ≤
      exp (r + (exp r-1)*load (fun j => rate d q T (i,j)) univ) := by
  let a (j) := rate d q T (i,j)
  let g (_ : Fin n) (b : Bool) := if b then exp (r:ℝ) else 1
  have hf (σ : Row n) : scoreRow σ ^ r = exp (r:ℝ) * ∏ j, g j (σ j) := by
    rw [scoreRow,← exp_nat_mul, mul_add,mul_one,exp_add,mul_sum,exp_sum]
    congr 1
    apply prod_congr rfl
    intro j _
    cases h : σ j <;> simp [g]
  change (∫ ω, (fun σ => scoreRow σ ^ r) (fun j => ω (i,j)) ∂fixed d q T) ≤ _
  rw [singleRow d q T i (fun σ => scoreRow σ ^ r)]
  have he : avg a (fun σ => scoreRow σ ^ r) = exp (r:ℝ) * avg a (fun σ => ∏ j,g j (σ j)) := by
    rw [avg,avg,mul_sum]
    exact sum_congr rfl fun σ _ => by rw [hf,mul_left_comm]
  change avg a _ ≤ exp (r + (exp r-1)*load a univ)
  rw [he,avg_product,exp_add,load,mul_sum,exp_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply prod_le_prod₀
  · intro j _
    exact sum_nonneg fun b _ => mul_nonneg measureReal_nonneg (by unfold g; split <;> positivity)
  · intro j _
    simp only [Fintype.sum_bool,g,if_true,Bool.false_eq_true,if_false,mul_one,atom_true,atom_false]
    linarith only [Real.add_one_le_exp ((exp (r:ℝ)-1)*prob (a j) n)]

end
end SpectralEdge.Unique
