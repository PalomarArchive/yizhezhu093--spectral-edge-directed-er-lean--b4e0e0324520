module

public import Eigenlists
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The finite-matrix determinant identity in Hermitization

Use the algebraically repeated roots of the Gram matrix to define
singular values. Positivity of these roots is verified from a kernel
vector; in particular the proof does not presume diagonalizability
of the original matrix. The extended logarithm is minus infinity at 0.
-/

@[expose] public section

namespace SpectralEdge.Hermitization
open Matrix Polynomial
open scoped BigOperators
noncomputable section

variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

theorem eval_charpoly (M : Sq) (z : ℂ) :
    M.charpoly.eval z = (z • (1 : Sq) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem shift_det (M : Sq) (z : ℂ) :
    (z • (1 : Sq) - M).det = ∏ i, (z - Eigenlists.spectrum M i) := by
  rw [← eval_charpoly, Eigenlists.factorization, Polynomial.eval_prod]
  simp

theorem shift_norm (M : Sq) (z : ℂ) :
    ‖(M - z • (1 : Sq)).det‖ = ∏ i, ‖z - Eigenlists.spectrum M i‖ := by
  rw [← neg_sub (z • (1 : Sq)) M, Matrix.det_neg, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, shift_det, norm_prod]

theorem norm_det (M : Sq) : ‖M.det‖ = ∏ i, ‖Eigenlists.spectrum M i‖ := by
  simpa using shift_norm M 0

theorem eigenvector (M : Sq) (i : Fin n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = Eigenlists.spectrum M i • v := by
  have h := (Eigenlists.root_iff M (Eigenlists.spectrum M i)).mp ⟨i, rfl⟩
  rw [Polynomial.IsRoot, eval_charpoly] at h
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hk
  exact ⟨v, hv, hk.symm⟩

private def energy (v : Fin n → ℂ) := ∑ i, Complex.normSq (v i)

private theorem energy_eq (v : Fin n → ℂ) :
    (energy v : ℂ) = star v ⬝ᵥ v := by
  simp [energy, dotProduct, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem energy_nonneg (v : Fin n → ℂ) : 0 ≤ energy v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem energy_pos {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < energy v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem gram_root (M : Sq) (i : Fin n) :
    ∃ t : ℝ, 0 ≤ t ∧ Eigenlists.spectrum (Mᴴ * M) i = (t : ℂ) := by
  obtain ⟨v, hv, he⟩ := eigenvector (Mᴴ * M) i
  refine ⟨energy (M *ᵥ v) / energy v,
    div_nonneg (energy_nonneg _) (energy_nonneg _), ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (energy_pos hv).ne'),
    energy_eq, energy_eq, ← smul_eq_mul, ← dotProduct_smul, ← he, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_conjTranspose, star_star]

/-- The nonnegative square roots of the Gram eigenvalues, with multiplicity. -/
def singular (M : Sq) (i : Fin n) :=
  Real.sqrt (Eigenlists.spectrum (Mᴴ * M) i).re

theorem singular_nonneg (M : Sq) (i : Fin n) : 0 ≤ singular M i := Real.sqrt_nonneg _

theorem singular_square (M : Sq) (i : Fin n) :
    singular M i ^ 2 = ‖Eigenlists.spectrum (Mᴴ * M) i‖ := by
  obtain ⟨t, ht, he⟩ := gram_root M i
  rw [singular, he, Complex.ofReal_re, Real.sq_sqrt ht,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

theorem det_singular (M : Sq) : ‖M.det‖ = ∏ i, singular M i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun i _ => singular_nonneg M i))).mp
  rw [← Finset.prod_pow]
  simp_rw [singular_square]
  rw [← norm_det, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, sq]

/-- Finite logarithms take their usual value except that log 0 = −∞. -/
def elog (x : ℝ) : EReal := if x = 0 then ⊥ else Real.log x

theorem elog_mul (x y : ℝ) : elog (x*y) = elog x + elog y := by
  by_cases hx : x = 0
  · simp [elog, hx]
  by_cases hy : y = 0
  · simp [elog, hy]
  rw [elog, if_neg (mul_ne_zero hx hy), Real.log_mul hx hy, EReal.coe_add,
    elog, if_neg hx, elog, if_neg hy]

theorem elog_prod {ι : Type} (I : Finset ι) (f : ι → ℝ) :
    elog (∏ i ∈ I, f i) = ∑ i ∈ I, elog (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [elog]
  | @insert i I hi h =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, elog_mul, h]

/-- The two representations of the finite logarithmic potential, valid
even at a characteristic root. The normalization is multiplication by 1/n. -/
theorem potential (M : Sq) (z : ℂ) :
    (((1 : ℝ) / n : ℝ) : EReal) * (∑ i, elog ‖z - Eigenlists.spectrum M i‖) =
      (((1 : ℝ) / n : ℝ) : EReal) * elog ‖(M - z • (1 : Sq)).det‖ ∧
    (((1 : ℝ) / n : ℝ) : EReal) * elog ‖(M - z • (1 : Sq)).det‖ =
      (((1 : ℝ) / n : ℝ) : EReal) * ∑ i, elog (singular (M - z • (1 : Sq)) i) := by
  constructor
  · rw [shift_norm, elog_prod]
  · rw [det_singular, elog_prod]

end
end SpectralEdge.Hermitization
