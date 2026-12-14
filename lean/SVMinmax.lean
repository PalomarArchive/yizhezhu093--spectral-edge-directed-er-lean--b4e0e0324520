module

public import SVOrdered

/-! ## A finite-dimensional min-max argument

The upper bound for the i-th singular value is proved by imposing i
linear conditions on vectors in the span of i+1 leading eigenvectors.
We use this both for interlacing and for comparisons between rectangular
matrices of different sizes.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix

variable {m n p q k : ℕ}

private def extend (k m : ℕ) : Vec k →ₗ[ℂ] Vec m where
  toFun x i := if h : i.val < k then x ⟨i.val,h⟩ else 0
  map_add' x y := by funext i; simp; split <;> simp
  map_smul' c x := by funext i; simp

private theorem extend_nonzero (h : k ≤ m) {x : Vec k} (hx : x ≠ 0) :
    extend k m x ≠ 0 := by
  intro e
  apply hx
  funext i
  simpa [extend] using congrFun e (Fin.castLE h i)

/-- A bound on a subspace cut out by at most i equations gives an
upper bound on the squared singular value with index i (zero-based). -/
theorem value_le (M : Mat n m) (i : Fin m) (B : Vec m →ₗ[ℂ] Vec k)
    (hk : k ≤ i.val) {b : ℝ}
    (hb : ∀ x, B x = 0 → energy (M *ᵥ x) ≤ b * energy x) : value M i ≤ b := by
  let T := B.comp ((basis M).mulVecLin.comp (extend (i.val+1) m))
  have h : LinearMap.ker T ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Vec, Module.finrank_pi]; omega)
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let u := extend (i.val+1) m y
  have hu : u ≠ 0 := extend_nonzero i.isLt hy'
  have hh := hb (basis M *ᵥ u) (LinearMap.mem_ker.mp hy)
  rw [energy_diag, energy_basis] at hh
  apply le_of_mul_le_mul_right _ (energy_pos hu)
  apply le_trans _ hh
  rw [energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases le_or_gt j i with hj | hj
  · exact mul_le_mul_of_nonneg_right (value_antitone M hj) (Complex.normSq_nonneg _)
  · have he : u j = 0 := by
      have hlt : ¬j.val < i.val+1 := Nat.not_lt.mpr (Nat.succ_le_of_lt hj)
      change (if h : j.val < i.val + 1 then y ⟨j.val, h⟩ else 0) = 0
      exact dif_neg hlt
    simp [he]

/-- The first i coordinates in the right singular basis. -/
def headMap (M : Mat n m) (i : Fin m) : Vec m →ₗ[ℂ] Vec i.val :=
  (LinearMap.funLeft ℂ ℂ (Fin.castLE i.isLt.le)).comp (basis M)ᴴ.mulVecLin

theorem tail_estimate (M : Mat n m) (i : Fin m) (x : Vec m) (hx : headMap M i x = 0) :
    energy (M *ᵥ x) ≤ value M i * energy x := by
  rw [energy_decomp, ← energy_coords M x]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases le_or_gt i j with hj | hj
  · exact mul_le_mul_of_nonneg_right (value_antitone M hj) (Complex.normSq_nonneg _)
  · have he : ((basis M)ᴴ *ᵥ x) j = 0 := congrFun hx ⟨j.val,hj⟩
    simp [he]

/-- Matrix comparison after an isometric embedding of input coordinates. -/
theorem value_compare (M : Mat n m) (N : Mat p q) (i : Fin m) (j : Fin q)
    (hij : j.val ≤ i.val) (T : Vec m →ₗ[ℂ] Vec q)
    (ht : ∀ x, energy (T x) = energy x)
    (hle : ∀ x, energy (M *ᵥ x) ≤ energy (N *ᵥ T x)) : value M i ≤ value N j := by
  apply value_le M i ((headMap N j).comp T) hij
  intro x hx
  exact (hle x).trans ((tail_estimate N j (T x) hx).trans_eq (by rw [ht]))

theorem sv_compare (M : Mat n m) (N : Mat p q) (i : Fin m) (j : Fin q)
    (hij : j.val ≤ i.val) (T : Vec m →ₗ[ℂ] Vec q)
    (ht : ∀ x, energy (T x) = energy x)
    (hle : ∀ x, energy (M *ᵥ x) ≤ energy (N *ᵥ T x)) : sv M i ≤ sv N j :=
  Real.sqrt_le_sqrt (value_compare M N i j hij T ht hle)

theorem sv_addRow (M : Mat n m) (X : Vec m) (i : Fin m) :
    sv M i ≤ sv (addRow M X) i := by
  apply sv_compare M _ i i le_rfl LinearMap.id (fun _ => rfl)
  intro x
  rw [LinearMap.id_apply,energy_addRow]
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

def dot (X : Vec m) : Vec m →ₗ[ℂ] ℂ where
  toFun x := X ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

/-- Cauchy interlacing on adding a row, including repeated singular values. -/
theorem sv_interlace (M : Mat n m) (X : Vec m) (i j : Fin m) (hij : i < j) :
    sv (addRow M X) j ≤ sv M i := by
  apply Real.sqrt_le_sqrt
  apply value_le _ _ ((dot X).vecCons (headMap M i)) hij
  intro x hx
  have he : X ⬝ᵥ x = 0 := congrFun hx 0
  have ht : headMap M i x = 0 := by
    funext k
    exact congrFun hx k.succ
  rw [energy_addRow, he, map_zero, zero_add]
  exact tail_estimate M i x ht

theorem value_adjoint_le (M : Mat n m) (i : Fin m) (j : Fin n) (hij : j.val ≤ i.val) :
    value M i ≤ value Mᴴ j := by
  apply value_le _ _ ((headMap Mᴴ j).comp M.mulVecLin) hij
  intro x hx
  rcases (energy_nonneg (M *ᵥ x)).eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg (value_nonneg _ _) (energy_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [← sq, mul_comm (value Mᴴ j), mul_assoc]
  exact (adjoint_bound M x).trans (mul_le_mul_of_nonneg_left
    (tail_estimate Mᴴ j (M *ᵥ x) hx) (energy_nonneg _))

theorem value_zero (M : Mat n m) (i : Fin m) (hi : n ≤ i.val) : value M i = 0 := by
  apply le_antisymm _ (value_nonneg _ _)
  apply value_le M i M.mulVecLin hi
  intro x hx
  change M *ᵥ x = 0 at hx
  simp [hx]

theorem singular_zero (M : Mat n m) (i : ℕ) (hi : n ≤ i) : singular M i = 0 := by
  unfold singular
  split
  next h => simp [sv, value_zero M ⟨i,h⟩ hi]
  · rfl

/-- Zero-padded singular lists agree for a matrix and its adjoint. -/
theorem singular_adjoint (M : Mat n m) (i : ℕ) : singular M i = singular Mᴴ i := by
  by_cases hm : i < m
  · by_cases hn : i < n
    · have h₁ := value_adjoint_le M ⟨i,hm⟩ ⟨i,hn⟩ le_rfl
      have h₂ := value_adjoint_le Mᴴ ⟨i,hn⟩ ⟨i,hm⟩ le_rfl
      rw [conjTranspose_conjTranspose] at h₂
      rw [singular, dif_pos hm, singular, dif_pos hn, sv, sv, le_antisymm h₁ h₂]
    · rw [singular_zero M i (not_lt.mp hn), singular, dif_neg hn]
  · rw [singular_zero Mᴴ i (not_lt.mp hm), singular, dif_neg hm]

end SpectralEdge.SingularUpdate
end
