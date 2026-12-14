module

public import Hermitization

/-! ## Singular values of a rectangular matrix

All indices are zero-based. Complex vectors are functions on a finite
set, and `energy` is their squared Euclidean norm. A singular value is
a square root of one of the ordered roots of the Gram polynomial,
with algebraic multiplicity. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix

abbrev Vec (m : ℕ) := Fin m → ℂ
abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ

variable {m n : ℕ}

def energy (x : Vec m) : ℝ := ∑ i, Complex.normSq (x i)

theorem energy_nonneg (x : Vec m) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_pos {x : Vec m} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

@[simp] theorem energy_zero : energy (0 : Vec m) = 0 := by simp [energy]

theorem energy_star (x : Vec m) : energy (star x) = energy x := by
  simp [energy, Complex.star_def]

theorem energy_eq (x : Vec m) : (energy x : ℂ) = star x ⬝ᵥ x := by
  simp [energy, dotProduct, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem energy_mulVec (M : Mat n m) (x : Vec m) :
    (energy (M *ᵥ x) : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
  rw [energy_eq, ← mulVec_mulVec, dotProduct_mulVec _ Mᴴ, vecMul_conjTranspose, star_star]

theorem cauchy (x y : Vec m) : Complex.normSq (x ⬝ᵥ y) ≤ energy x * energy y := by
  rw [Complex.normSq_eq_norm_sq, dotProduct]
  have h := norm_sum_le (Finset.univ : Finset (Fin m)) (fun i => x i * y i)
  simp_rw [norm_mul] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [energy, Complex.sq_norm] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem adjoint_bound (M : Mat n m) (x : Vec m) :
    energy (M *ᵥ x) ^ 2 ≤ energy x * energy (Mᴴ *ᵥ (M *ᵥ x)) := by
  have h := cauchy (star x) (Mᴴ *ᵥ (M *ᵥ x))
  rw [energy_star, mulVec_mulVec, ← energy_mulVec] at h
  simpa [sq] using h

def value (M : Mat n m) (i : Fin m) := ‖Eigenlists.spectrum (Mᴴ * M) i‖

def sv (M : Mat n m) (i : Fin m) := Real.sqrt (value M i)

/-- Extension by zeros when comparing different numbers of columns. -/
def singular (M : Mat n m) (i : ℕ) := if h : i < m then sv M ⟨i,h⟩ else 0

@[simp] theorem singular_fin (M : Mat n m) (i : Fin m) : singular M i = sv M i := by
  simp [singular]

theorem value_antitone (M : Mat n m) : Antitone (value M) :=
  Eigenlists.ordered (Mᴴ * M)

theorem value_nonneg (M : Mat n m) (i : Fin m) : 0 ≤ value M i := norm_nonneg _

theorem sv_nonneg (M : Mat n m) (i : Fin m) : 0 ≤ sv M i := Real.sqrt_nonneg _

theorem sv_sq (M : Mat n m) (i : Fin m) : sv M i ^ 2 = value M i :=
  Real.sq_sqrt (value_nonneg M i)

theorem sv_antitone (M : Mat n m) : Antitone (sv M) :=
  fun _ _ h => Real.sqrt_le_sqrt (value_antitone M h)

theorem singular_nonneg (M : Mat n m) (i : ℕ) : 0 ≤ singular M i := by
  unfold singular
  split
  · exact sv_nonneg _ _
  · exact le_rfl

theorem singular_antitone (M : Mat n m) : Antitone (singular M) := by
  intro i j hij
  by_cases hj : j < m
  · rw [singular, dif_pos hj, singular, dif_pos (hij.trans_lt hj)]
    exact sv_antitone M hij
  · rw [singular, dif_neg hj]
    exact singular_nonneg _ _

theorem sv_square (M : Mat n n) (i : Fin n) :
    sv M i = Hermitization.singular M i :=
  (sq_eq_sq₀ (sv_nonneg M i) (Hermitization.singular_nonneg M i)).mp
    ((sv_sq M i).trans (Hermitization.singular_square M i).symm)

theorem det_sv (M : Mat n n) : ‖M.det‖ = ∏ i, sv M i := by
  simp_rw [sv_square, Hermitization.det_singular]

theorem gram_spectrum (M : Mat n m) (i : Fin m) :
    Eigenlists.spectrum (Mᴴ * M) i = (value M i : ℂ) := by
  obtain ⟨v, hv, he⟩ := Hermitization.eigenvector (Mᴴ * M) i
  have hc : Eigenlists.spectrum (Mᴴ * M) i = ((energy (M *ᵥ v) / energy v : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (energy_pos hv).ne'),
      energy_mulVec, he, dotProduct_smul, smul_eq_mul, energy_eq]
  have hp := div_nonneg (energy_nonneg (M *ᵥ v)) (energy_nonneg v)
  rw [value, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]

/-- Add one row at the front. -/
def addRow (M : Mat n m) (X : Vec m) : Mat (n+1) m :=
  Matrix.of (Fin.cons (α := fun _ => Vec m) X M)

theorem energy_addRow (M : Mat n m) (X x : Vec m) :
    energy (addRow M X *ᵥ x) = Complex.normSq (X ⬝ᵥ x) + energy (M *ᵥ x) := by
  rw [energy, Fin.sum_univ_succ]
  simp only [energy, addRow, mulVec, of_apply]
  congr 1

end SpectralEdge.SingularUpdate
end
