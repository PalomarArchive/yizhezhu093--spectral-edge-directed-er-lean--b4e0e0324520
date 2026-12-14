module

public import SVProjection

/-! ## Triangular compression for one added row

Restrict the original input space to the first ℓ singular directions
and the normalized projection of Xᴴ onto the remaining space. Shrinking
the first ℓ diagonal entries can only decrease the squared norm. This
yields a triangular matrix, whose determinant gives the desired product.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix

variable {m n ℓ : ℕ}

def base (τ : Fin ℓ → ℝ) : Mat ℓ (ℓ+1) :=
  Matrix.of fun i => Pi.single i.succ (τ i : ℂ)

theorem energy_base (τ : Fin ℓ → ℝ) (x : Vec (ℓ+1)) :
    energy (base τ *ᵥ x) = ∑ i, τ i ^ 2 * Complex.normSq (x i.succ) := by
  simp only [energy, base, mulVec, of_apply, single_dotProduct, map_mul, Complex.normSq_ofReal,
    sq]

theorem bound_base (τ : Fin ℓ → ℝ) {a : ℝ} (hτ : ∀ i, τ i ^ 2 ≤ a ^ 2)
    (x : Vec (ℓ+1)) : energy (base τ *ᵥ x) ≤ a ^ 2 * energy x := by
  rw [energy_base, energy, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hτ i) (Complex.normSq_nonneg _))

/-- Singular values of the compressed matrix except for the first one
are bounded by the diagonal cap. -/
theorem bound_rest (τ : Fin ℓ → ℝ) {a : ℝ} (hτ : ∀ i, τ i ^ 2 ≤ a ^ 2)
    (X : Vec (ℓ+1)) (i : Fin (ℓ+1)) (hi : 0 < i.val) :
    sv (addRow (base τ) X) i ^ 2 ≤ a ^ 2 := by
  rw [sv_sq]
  apply value_le _ _ ((dot X).vecCons (0 : Vec (ℓ+1) →ₗ[ℂ] Vec 0)) hi
  intro x hx
  have he : X ⬝ᵥ x = 0 := congrFun hx 0
  rw [energy_addRow,he,map_zero,zero_add]
  exact bound_base τ hτ x

theorem bound_top (τ : Fin ℓ → ℝ) {a : ℝ} (hτ : ∀ i, τ i ^ 2 ≤ a ^ 2)
    (X : Vec (ℓ+1)) : sv (addRow (base τ) X) 0 ^ 2 ≤ energy X + a ^ 2 := by
  rw [sv_sq]
  apply value_le _ _ (0 : Vec (ℓ+1) →ₗ[ℂ] Vec 0) (Nat.zero_le _)
  intro x _
  rw [energy_addRow,add_mul]
  exact add_le_add (cauchy X x) (bound_base τ hτ x)

/-- Exact product identity by expanding the first column. -/
theorem triangular_det (τ : Fin ℓ → ℝ) (X : Vec (ℓ+1)) :
    (addRow (base τ) X).det = X 0 * ∏ i, (τ i : ℂ) := by
  let T := addRow (base τ) X
  have hz (i : Fin ℓ) : T i.succ 0 = 0 := by
    change base τ i 0 = 0
    simp [base]
  have hsub : T.submatrix Fin.succ Fin.succ = diagonal (fun i => (τ i : ℂ)) := by
    ext i j
    change base τ i j.succ = diagonal (fun i => (τ i : ℂ)) i j
    by_cases h : i = j
    · subst j
      simp [base]
    · simp [base, h, Ne.symm h]
  change T.det = _
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, hsub, det_diagonal]
  rfl

def triangle (M : Mat n m) (X : Vec m) (h : ℓ ≤ m) (τ : Fin ℓ → ℝ) :=
  addRow (base τ) (compressed h (X ᵥ* basis M))

theorem triangle_prod (M : Mat n m) (X : Vec m) (h : ℓ ≤ m) (τ : Fin ℓ → ℝ) :
    ∏ i, sv (triangle M X h τ) i ^ 2 =
      energy (projection M ℓ *ᵥ star X) * ∏ i, τ i ^ 2 := by
  rw [Finset.prod_pow, ← det_sv, triangle, triangular_det, norm_mul, norm_prod, mul_pow,
    ← Finset.prod_pow, projection_energy]
  simp only [compressed, Fin.cons_zero, Complex.sq_norm, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (mass_nonneg _ _)]

set_option maxHeartbeats 800000 in
theorem triangle_le (M : Mat n m) (X : Vec m) (h : ℓ < m) (τ : Fin ℓ → ℝ)
    (hp : 0 < energy (projection M ℓ *ᵥ star X))
    (hτ : ∀ i, τ i ^ 2 ≤ value M (Fin.castLE h.le i)) (i : Fin (ℓ+1)) :
    sv (triangle M X h.le τ) i ≤ sv (addRow M X) (Fin.castLE h i) := by
  let Y := X ᵥ* basis M
  rw [projection_energy] at hp
  apply sv_compare _ _ i (Fin.castLE h i) le_rfl ((basis M).mulVecLin.comp (inject ℓ Y))
  · intro x
    exact (energy_basis M _).trans (inject_energy h.le Y hp x)
  intro x
  change energy (addRow (base τ) (compressed h.le Y) *ᵥ x) ≤
    energy (addRow M X *ᵥ (basis M *ᵥ inject ℓ Y x))
  rw [energy_addRow,energy_addRow, dotProduct_mulVec, inject_dot h.le Y hp, energy_diag,
    energy_base, split_sum h.le (fun i => value M i * Complex.normSq (inject ℓ Y x i))]
  apply add_le_add le_rfl
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (value_nonneg _ _) (Complex.normSq_nonneg _))
  apply Finset.sum_le_sum
  intro j _
  rw [inject_front]
  exact mul_le_mul_of_nonneg_right (hτ j) (Complex.normSq_nonneg _)

end SpectralEdge.SingularUpdate
end
