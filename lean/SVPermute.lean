module

public import SVDestination

/-! ## Permutation invariance of the ordered singular list -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix

variable {n m : ℕ}

theorem energy_permute (x : Vec m) (e : Equiv.Perm (Fin m)) :
    energy (x ∘ e) = energy x :=
  Equiv.sum_comp e (fun j => Complex.normSq (x j))

theorem energy_submatrix (M : Mat n m) (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m)) :
    (∑ i, energy (M.submatrix e f i)) = ∑ i, energy (M i) := by
  have h (i : Fin n) : energy (M.submatrix e f i) = energy (M (e i)) :=
    energy_permute (M (e i)) f
  simp_rw [h]
  exact Equiv.sum_comp e (fun j => energy (M j))

theorem sv_submatrix (M : Mat n m) (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (i : Fin m) : sv (M.submatrix e f) i = sv M i := by
  apply le_antisymm
  · apply sv_compare _ _ _ _ le_rfl (LinearMap.funLeft ℂ ℂ f.symm) (fun x =>
      energy_permute x f.symm)
    intro x
    rw [submatrix_mulVec_equiv,energy_permute]
    exact le_rfl
  · apply sv_compare _ _ _ _ le_rfl (LinearMap.funLeft ℂ ℂ f) (fun x =>
      energy_permute x f)
    intro x
    rw [submatrix_mulVec_equiv,energy_permute]
    change _ ≤ energy (M *ᵥ ((x ∘ f) ∘ f.symm))
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

theorem singular_submatrix (M : Mat n m) (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (i : ℕ) : singular (M.submatrix e f) i = singular M i := by
  unfold singular
  split
  · exact sv_submatrix M e f _
  · rfl

theorem square_submatrix (M : Mat n n) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    Hermitization.singular (M.submatrix e e) i = Hermitization.singular M i := by
  rw [← sv_square, ← sv_square, sv_submatrix]

theorem cost_submatrix (M : Mat n n) (e : Equiv.Perm (Fin n)) (w r : ℕ) :
    cost (M.submatrix e e) w r = cost M w r := by
  simp_rw [cost, active, window, singular_submatrix]

end SpectralEdge.SingularUpdate
end
