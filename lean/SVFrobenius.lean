module

public import SingularUpdate

/-! ## Frobenius bounds for the small singular subspace

The projection rows have squared norms at most one; their total energy
is the dimension of the subspace. The image matrix has small Frobenius
norm if the singular values in the subspace are small.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {n m k ℓ : ℕ}

theorem sum_row_eq_col (M : Mat n m) :
    (∑ i, energy (M i)) = ∑ j, energy (Mᵀ j) := by
  unfold energy
  rw [Finset.sum_comm]
  rfl

theorem row_trace (M : Mat n m) :
    ((∑ i, energy (M i) : ℝ) : ℂ) = (Mᴴ * M).trace := by
  rw [sum_row_eq_col,Complex.ofReal_sum,trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [energy_eq]
  rfl

theorem singular_sum (M : Mat n m) :
    ∑ i, energy (M i) = ∑ j : Fin m, singular M j.val ^ 2 := by
  apply Complex.ofReal_injective
  rw [row_trace, ← Matrix.one_mul (Mᴴ * M), ← basis_right M,
    Matrix.mul_assoc, Matrix.trace_mul_comm, basis_gram, Matrix.trace_diagonal]
  simp_rw [singular_fin, sv_sq, Complex.ofReal_sum]

theorem singular_sum_bound (M : Mat n m) (hk : k < m) :
    ((k:ℝ)+1) * singular M k ^ 2 ≤ ∑ i, energy (M i) := by
  rw [singular_sum, split_sum (show k+1 ≤ m from hk)]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ = ∑ _ : Fin (k+1), singular M k ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (singular_nonneg _ _)
      (singular_antitone M (Nat.le_of_lt_succ i.isLt)) 2

theorem projection_contract (M : Mat n m) (ℓ : ℕ) (x : Vec m) :
    energy (projection M ℓ *ᵥ x) ≤ energy x := by
  rw [← energy_coords M, ← energy_coords M x]
  apply Finset.sum_le_sum
  intro i _
  rw [projection_coords]
  split
  · rw [map_zero]
    exact Complex.normSq_nonneg _
  · exact le_rfl

theorem projection_row (M : Mat n m) (ℓ : ℕ) (i : Fin m) :
    energy (projection M ℓ i) ≤ 1 := by
  have he := projection_contract M ℓ (Pi.single i 1)
  rw [mulVec_single_one] at he
  have hs : col (projection M ℓ) i = star (projection M ℓ i) := by
    funext j
    exact congrArg (fun P : Mat m m => P j i) (projection_hermitian M ℓ).symm
  rw [hs,energy_star] at he
  exact he.trans_eq (by simp [energy,Pi.single_apply])

theorem projection_total (M : Mat n m) (h : ℓ ≤ m) :
    (∑ i, energy (projection M ℓ i)) = ((m-ℓ : ℕ):ℝ) := by
  have hc : (trailing m ℓ).card = m-ℓ := by
    have hn := split_sum h (fun _ => (1:ℕ))
    simp at hn
    omega
  apply Complex.ofReal_injective
  rw [row_trace,projection_hermitian,projection_sq,projection,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,basis_left,Matrix.one_mul,mask,Matrix.trace_diagonal,
    split_sum h, ← hc, Complex.ofReal_natCast]
  have hz (i : Fin m) (hi : i ∈ trailing m ℓ) :
      (if i.val < ℓ then (0:ℂ) else 1) = 1 := if_neg (Finset.mem_filter.mp hi).2
  rw [Finset.sum_congr rfl hz]
  simp

theorem projection_residual (M : Mat n m) (ℓ : ℕ) (x : Vec m) :
    energy (M *ᵥ (projection M ℓ *ᵥ x)) ≤
      singular M ℓ ^ 2 * energy (projection M ℓ *ᵥ x) := by
  rw [energy_decomp, ← energy_coords M (projection M ℓ *ᵥ x), energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [projection_coords]
  split
  · simp
  next hi =>
    rw [← sv_sq, ← singular_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (singular_nonneg _ _)
      (singular_antitone M (not_lt.mp hi)) 2) (Complex.normSq_nonneg _)

theorem projection_frobenius (M : Mat n m) (h : ℓ ≤ m) :
    (∑ i, energy ((M * projection M ℓ) i)) ≤ singular M ℓ ^ 2 * ((m-ℓ : ℕ):ℝ) := by
  rw [← projection_total M h, sum_row_eq_col, sum_row_eq_col (projection M ℓ),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hv := projection_residual M ℓ (Pi.single i 1)
  rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at hv
  exact hv

end SpectralEdge.SingularUpdate
end
