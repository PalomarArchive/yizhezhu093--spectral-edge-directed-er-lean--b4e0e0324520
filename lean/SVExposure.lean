module

public import SVFrobenius

/-! ## Exposing a column followed by a row

We add the column and row at the front. The column consists of the
entries below the new corner; the row includes the corner. Repeated
singular values and zero products are allowed throughout.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {m n k ℓ : ℕ}

theorem projection_col_energy (M : Mat n m) (ℓ : ℕ) (i : Fin m) :
    energy (fun j => projection M ℓ j i) = energy (projection M ℓ i) := by
  have hs : (fun j => projection M ℓ j i) = star (projection M ℓ i) := by
    funext j
    exact congrArg (fun P : Mat m m => P j i) (projection_hermitian M ℓ).symm
  rw [hs,energy_star]

def addCol (M : Mat n m) (Y : Vec n) : Mat n (m+1) := (addRow Mᴴ (star Y))ᴴ

def expose (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) : Mat (n+1) (n+1) :=
  addRow (addCol M Y) X

@[simp] theorem addCol_zero (M : Mat n m) (Y : Vec n) (i : Fin n) : addCol M Y i 0 = Y i := by
  change (starRingEnd ℂ) (star Y i) = Y i
  simp

@[simp] theorem addCol_succ (M : Mat n m) (Y : Vec n) (i : Fin n) (j : Fin m) :
    addCol M Y i j.succ = M i j := by
  change (starRingEnd ℂ) (Mᴴ j i) = M i j
  simp

@[simp] theorem expose_zero (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (j : Fin (n+1)) :
    expose M Y X 0 j = X j := rfl

@[simp] theorem expose_succ_zero (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (i : Fin n) :
    expose M Y X i.succ 0 = Y i := by
  change addCol M Y i 0 = Y i
  exact addCol_zero M Y i

@[simp] theorem expose_succ_succ (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (i j : Fin n) :
    expose M Y X i.succ j.succ = M i j := by
  change addCol M Y i j.succ = M i j
  exact addCol_succ M Y i j

theorem expose_submatrix (A : Mat (n+1) (n+1)) :
    expose (A.submatrix Fin.succ Fin.succ) (fun i => A i.succ 0) (A 0) = A := by
  ext i j
  cases i using Fin.cases
  · simp
  cases j using Fin.cases <;> simp

theorem interlace_col (M : Mat n m) (Y : Vec n) (i : ℕ) :
    singular (addCol M Y) (i+1) ≤ singular M i ∧ singular M i ≤ singular (addCol M Y) i := by
  rw [addCol, ← singular_adjoint (addRow Mᴴ (star Y)),
    ← singular_adjoint (addRow Mᴴ (star Y)), singular_adjoint M]
  exact interlace _ _ _

theorem window_adjoint (M : Mat n m) (k ℓ : ℕ) : window Mᴴ k ℓ = window M k ℓ := by
  simp_rw [window, ← singular_adjoint M]

theorem window_mono {p q : ℕ} {M : Mat n m} {N : Mat p q}
    (h : ∀ i, singular M i ≤ singular N i) (k ℓ : ℕ) :
    window M k ℓ ≤ window N k ℓ :=
  prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => pow_le_pow_left₀
    (singular_nonneg _ _) (h _) 2)

theorem window_row (M : Mat n m) (X : Vec m) (k ℓ : ℕ) :
    window M k ℓ ≤ window (addRow M X) k ℓ :=
  window_mono (fun i => (interlace M X i).2) k ℓ

theorem window_col (M : Mat n m) (Y : Vec n) (k ℓ : ℕ) :
    window M k ℓ ≤ window (addCol M Y) k ℓ :=
  window_mono (fun i => (interlace_col M Y i).2) k ℓ

/-- Unsuccessful exposure: the same window can always be retained. -/
theorem window_expose (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (k ℓ : ℕ) :
    window M k ℓ ≤ window (expose M Y X) k ℓ :=
  (window_col M Y k ℓ).trans (window_row _ X k ℓ)

theorem slide (M : Mat n m) (hk : k < ℓ) :
    singular M ℓ ^ 2 * window M k ℓ = singular M k ^ 2 * window M (k+1) (ℓ+1) := by
  rw [mul_comm,window, ← prod_Ico_succ_top hk.le, prod_eq_prod_Ico_succ_bot
    (hk.trans (Nat.lt_succ_self ℓ))]
  rfl

/-- One shift succeeds either by a projection bound or because the
next singular value of the old matrix is already large enough. -/
theorem row_step (M : Mat n m) (X : Vec m) (hk : k < ℓ) (hl : ℓ < m) {e : ℝ}
    (he : e ≤ energy (projection M ℓ *ᵥ star X) ∨ e ≤ singular M ℓ ^ 2) :
    e * window M k ℓ ≤
      (energy X + singular M k ^ 2) * window (addRow M X) (k+1) (ℓ+1) := by
  rcases he with h | h
  · exact (mul_le_mul_of_nonneg_right h (window_nonneg _ _ _)).trans (product_update M X hk hl)
  apply (mul_le_mul_of_nonneg_right h (window_nonneg _ _ _)).trans
  rw [slide M hk]
  exact mul_le_mul (le_add_of_nonneg_left (energy_nonneg _)) (window_row _ _ _ _)
    (window_nonneg _ _ _) (add_nonneg (energy_nonneg _) (sq_nonneg _))

theorem col_step (M : Mat n m) (Y : Vec n) (hk : k < ℓ) (hl : ℓ < n) {e : ℝ}
    (he : e ≤ energy (projection Mᴴ ℓ *ᵥ Y) ∨ e ≤ singular M ℓ ^ 2) :
    e * window M k ℓ ≤
      (energy Y + singular M k ^ 2) * window (addCol M Y) (k+1) (ℓ+1) := by
  rw [addCol,window_adjoint]
  rw [singular_adjoint M ℓ] at he
  have h := row_step Mᴴ (star Y) hk hl (e := e) (by rw [star_star]; exact he)
  rw [window_adjoint, energy_star, ← singular_adjoint M k] at h
  exact h

/-- Advance once using only the row; the inserted column may be arbitrary. -/
theorem one_step (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (hk : k < ℓ) (hl : ℓ ≤ n)
    {e : ℝ} (hp : 0 ≤ e)
    (he : e ≤ energy (projection (addCol M Y) ℓ *ᵥ star X) ∨ e ≤ singular M ℓ ^ 2) :
    e * window M k ℓ ≤ (energy X + singular (addCol M Y) k ^ 2) *
      window (expose M Y X) (k+1) (ℓ+1) := by
  refine (mul_le_mul_of_nonneg_left (window_col M Y k ℓ) hp).trans
    (row_step _ X hk (Nat.lt_succ_of_le hl) ?_)
  exact he.imp_right fun h => h.trans (pow_le_pow_left₀ (singular_nonneg _ _)
    (interlace_col M Y ℓ).2 2)

/-- Advance twice. By interlacing the second denominator is bounded
using the old singular value at the start of the window. -/
theorem two_step (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (hk : k < ℓ) (hl : ℓ < n)
    {e : ℝ} (hp : 0 ≤ e)
    (hy : e ≤ energy (projection Mᴴ ℓ *ᵥ Y) ∨ e ≤ singular M ℓ ^ 2)
    (hx : e ≤ energy (projection (addCol M Y) (ℓ+1) *ᵥ star X) ∨
      e ≤ singular (addCol M Y) (ℓ+1) ^ 2) :
    e ^ 2 * window M k ℓ ≤ (energy Y + singular M k ^ 2) *
      (energy X + singular M k ^ 2) * window (expose M Y X) (k+2) (ℓ+2) := by
  have hy' := col_step M Y hk hl hy
  have hx' := row_step (addCol M Y) X (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hl) hx
  have hc := pow_le_pow_left₀ (singular_nonneg _ _) (interlace_col M Y k).1 2
  rw [sq e, mul_assoc]
  apply (mul_le_mul_of_nonneg_left hy' hp).trans
  rw [mul_left_comm, mul_assoc (energy Y + _)]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (energy_nonneg _) (sq_nonneg _))
  exact hx'.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hc) (window_nonneg _ _ _))

/-- Simultaneous projection bounds, or one lower bound on the old
spectrum, suffice for two successful shifts. -/
theorem two_step_or (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (hk : k < ℓ) (hl : ℓ < n)
    {e : ℝ} (hp : 0 ≤ e)
    (he : (e ≤ energy (projection Mᴴ ℓ *ᵥ Y) ∧
      e ≤ energy (projection (addCol M Y) (ℓ+1) *ᵥ star X)) ∨
      e ≤ singular M (ℓ+1) ^ 2) :
    e ^ 2 * window M k ℓ ≤ (energy Y + singular M k ^ 2) *
      (energy X + singular M k ^ 2) * window (expose M Y X) (k+2) (ℓ+2) := by
  apply two_step M Y X hk hl hp
  · exact he.imp And.left fun h => h.trans (pow_le_pow_left₀ (singular_nonneg _ _)
      (singular_antitone M (Nat.le_succ ℓ)) 2)
  · exact he.imp And.right fun h => h.trans (pow_le_pow_left₀ (singular_nonneg _ _)
      (interlace_col M Y (ℓ+1)).2 2)

end SpectralEdge.SingularUpdate
end
