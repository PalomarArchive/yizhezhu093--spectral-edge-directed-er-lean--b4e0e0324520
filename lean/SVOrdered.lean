module

public import SVBasic
public import Mathlib.Analysis.Matrix.Spectrum

/-! ## Right singular coordinates

Diagonalize the Gram matrix and permute the resulting columns using
the fibers of the eigenvalue map. This orders repeated eigenvalues
without any simplicity hypothesis. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Polynomial

variable {m n : ℕ}

private theorem diag_roots (A U : Mat m m) (u : Vec m)
    (hu : Uᴴ * U = 1) (he : Uᴴ * A * U = diagonal u) :
    (Finset.univ : Finset (Fin m)).val.map u = A.charpoly.roots := by
  have hd : A.charpoly = ∏ i, (X - C (u i)) := by
    apply Polynomial.funext
    intro z
    have ht : Uᴴ * (z • (1 : Mat m m) - A) * U = diagonal (fun i => z - u i) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hu, he, Matrix.smul_one_eq_diagonal, ← diagonal_sub]
    have hone : Uᴴ.det * U.det = 1 := by rw [← det_mul, hu, det_one]
    rw [Hermitization.eval_charpoly, ← one_mul (det _), ← hone, mul_right_comm,
      ← det_mul, ← det_mul, ht, det_diagonal, Polynomial.eval_prod]
    simp
  rw [hd, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
    (fun _ _ => X_sub_C_ne_zero _))]
  simp_rw [roots_X_sub_C]
  rw [Multiset.bind_singleton]

private theorem sort_equiv (A : Mat m m) (u : Vec m)
    (h : (Finset.univ : Finset (Fin m)).val.map u = A.charpoly.roots) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, u (e i) = Eigenlists.spectrum A i := by
  classical
  have hc (z : ℂ) : Fintype.card {i // Eigenlists.spectrum A i = z} =
      Fintype.card {i // u i = z} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Eigenlists.multiplicity,
      ← Polynomial.count_roots, ← h, Multiset.count_map]
    simp only [eq_comm (a := z)]
    rfl
  let e (z : ℂ) := Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

set_option maxHeartbeats 1200000 in
theorem diagonalization (M : Mat n m) :
    ∃ U : Mat m m, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * (Mᴴ * M) * U = diagonal (fun i => (value M i : ℂ)) := by
  let h := Matrix.isHermitian_conjTranspose_mul_self M
  let V : Mat m m := h.eigenvectorUnitary
  let u : Vec m := fun i => (h.eigenvalues i : ℂ)
  have hv : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hv' : V * Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : Vᴴ * (Mᴴ * M) * V = diagonal u := by
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hs' : Mᴴ * M = V * diagonal u * Vᴴ := by
      simpa [V, u, Function.comp_def, Matrix.star_eq_conjTranspose] using hs
    rw [hs']
    calc Vᴴ * (V * diagonal u * Vᴴ) * V
        = (Vᴴ * V) * diagonal u * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = diagonal u := by rw [hv, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨e,hs⟩ := sort_equiv _ _ (diag_roots _ _ _ hv he)
  let U := V.submatrix id e
  have hu : Uᴴ * U = 1 := by
    change (Vᴴ).submatrix e id * V.submatrix id e = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hv, submatrix_one_equiv]
  refine ⟨U,hu,mul_eq_one_comm.mp hu,?_⟩
  have h' : u ∘ e = fun i => (value M i : ℂ) := funext fun i =>
    (hs i).trans (gram_spectrum M i)
  change (Vᴴ).submatrix e id * (Mᴴ * M) * V.submatrix id e = _
  have ha : (Vᴴ).submatrix e id * (Mᴴ * M) = (Vᴴ * (Mᴴ * M)).submatrix e id :=
    (Matrix.submatrix_mul Vᴴ (Mᴴ * M) e id id Function.bijective_id).symm
  rw [ha, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, he,
    submatrix_diagonal_equiv, h']

def basis (M : Mat n m) : Mat m m := (diagonalization M).choose

theorem basis_left (M : Mat n m) : (basis M)ᴴ * basis M = 1 :=
  (diagonalization M).choose_spec.1

theorem basis_right (M : Mat n m) : basis M * (basis M)ᴴ = 1 :=
  (diagonalization M).choose_spec.2.1

theorem basis_gram (M : Mat n m) :
    (basis M)ᴴ * (Mᴴ * M) * basis M = diagonal (fun i => (value M i : ℂ)) :=
  (diagonalization M).choose_spec.2.2

theorem energy_basis (M : Mat n m) (x : Vec m) : energy (basis M *ᵥ x) = energy x := by
  apply Complex.ofReal_injective
  rw [energy_mulVec, basis_left, one_mulVec, energy_eq]

theorem energy_coords (M : Mat n m) (x : Vec m) : energy ((basis M)ᴴ *ᵥ x) = energy x := by
  apply Complex.ofReal_injective
  rw [energy_mulVec, conjTranspose_conjTranspose, basis_right, one_mulVec, energy_eq]

theorem energy_diag (M : Mat n m) (x : Vec m) :
    energy (M *ᵥ (basis M *ᵥ x)) = ∑ i, value M i * Complex.normSq (x i) := by
  apply Complex.ofReal_injective
  rw [mulVec_mulVec, energy_mulVec, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (basis M)ᴴ, ← Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc, basis_gram,
    dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
    Pi.star_apply, Complex.star_def]
  ring

theorem energy_decomp (M : Mat n m) (x : Vec m) :
    energy (M *ᵥ x) = ∑ i, value M i * Complex.normSq (((basis M)ᴴ *ᵥ x) i) := by
  rw [← energy_diag, mulVec_mulVec x, basis_right, one_mulVec]

end SpectralEdge.SingularUpdate
end
