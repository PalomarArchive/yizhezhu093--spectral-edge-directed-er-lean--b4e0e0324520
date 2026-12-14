module

public import SVExposure

/-! ## Quantified successful steps

A logarithmic cost D means that each of the two squared window
products may lose a factor exp(D). The column and row tests are
separate; one can pass by the old singular value, the other by the
projection bound. At offset zero only a row test is needed.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {m n r s w k ℓ : ℕ} {D : ℝ}

theorem projection_mono (M : Mat n m) (x : Vec m) {i j : ℕ} (h : i ≤ j) :
    energy (projection M j *ᵥ x) ≤ energy (projection M i *ᵥ x) := by
  rw [← star_star x, projection_energy, projection_energy]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Complex.normSq_nonneg _)
  intro a ha
  exact Finset.mem_filter.mpr ⟨mem_univ _,fun h' =>
    (Finset.mem_filter.mp ha).2 (h'.trans_le h)⟩

/-- One test. Column exposure uses the adjoint and conjugated column. -/
def passes (M : Mat n m) (X : Vec m) (k ℓ : ℕ) (D : ℝ) : Prop :=
  energy X + singular M k ^ 2 ≤ Real.exp D * energy (projection M ℓ *ᵥ star X) ∨
  energy X + singular M k ^ 2 ≤ Real.exp D * singular M ℓ ^ 2

theorem passes.of_projection (M : Mat n m) (X : Vec m) {j : ℕ} (hj : ℓ ≤ j)
    {e : ℝ} (ha : energy X + singular M k ^ 2 ≤ Real.exp D * e)
    (he : e ≤ energy (projection M j *ᵥ star X)) : passes M X k ℓ D :=
  Or.inl (ha.trans (mul_le_mul_of_nonneg_left (he.trans (projection_mono M _ hj))
    (Real.exp_pos _).le))

theorem passes.of_large (M : Mat n m) (X : Vec m) {j : ℕ} (hj : ℓ ≤ j)
    {e : ℝ} (ha : energy X + singular M k ^ 2 ≤ Real.exp D * e)
    (he : e ≤ singular M j ^ 2) : passes M X k ℓ D :=
  Or.inr (ha.trans (mul_le_mul_of_nonneg_left
    (he.trans (pow_le_pow_left₀ (singular_nonneg _ _) (singular_antitone M hj) 2))
    (Real.exp_pos _).le))

theorem passes.bound {M : Mat n m} {X : Vec m} (h : passes M X k ℓ D)
    (hk : k < ℓ) (hl : ℓ < m) :
    window M k ℓ ≤ Real.exp D * window (addRow M X) (k+1) (ℓ+1) := by
  rcases (window_nonneg M k ℓ).eq_or_lt with h0 | hp
  · rw [← h0]
    exact mul_nonneg (Real.exp_pos _).le (window_nonneg _ _ _)
  have ha := add_pos_of_nonneg_of_pos (energy_nonneg X) (sq_pos_of_pos
    ((window_pos_iff _ _ _).mp hp k (mem_Ico.mpr ⟨le_rfl,hk⟩)))
  let e := (energy X + singular M k ^ 2) / Real.exp D
  have he : e ≤ energy (projection M ℓ *ᵥ star X) ∨ e ≤ singular M ℓ ^ 2 :=
    h.imp (fun hh => (div_le_iff₀' (Real.exp_pos _)).mpr hh)
      (fun hh => (div_le_iff₀' (Real.exp_pos _)).mpr hh)
  have hh := row_step M X hk hl he
  unfold e at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_assoc,
    mul_comm (window _ _ _) (Real.exp D)] at hh
  exact le_of_mul_le_mul_left hh ha

/-- The active interval has width w and omits r positions at the
bottom of the spectrum. -/
def active (M : Mat n n) (w r : ℕ) := window M (n-r-w) (n-r)

def cost (M : Mat n n) (w r : ℕ) := -Real.log (active M w r) / 2

theorem cost_eq (M : Mat n n) (h : 0 < active M w r) :
    cost M w r = ∑ i ∈ Ico (n-r-w) (n-r), -Real.log (singular M i) := by
  unfold cost active
  rw [log_window M h, Finset.sum_neg_distrib]
  ring

/-- The added column below the corner. -/
def column (N : Mat (n+1) (n+1)) : Vec n := fun i => N i.succ 0

/-- Success in the walk. If r is positive, both the column and the
row advance the window; for r = 0 it advances only once, by the row. -/
def success (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (w r : ℕ) (D : ℝ) : Prop :=
  if r = 0 then passes (addCol M Y) X (n-w) n D
  else passes Mᴴ (star Y) (n-r-w) (n-r) D ∧
    passes (addCol M Y) X (n-r-w+1) (n-r+1) D

theorem success.bound {M : Mat n n} {Y : Vec n} {X : Vec (n+1)}
    (h : success M Y X w r D) (hD : 0 ≤ D) (hw : 0 < w) (hr : r+w ≤ n) :
    active M w r ≤ Real.exp (2*D) * active (expose M Y X) w (r-1) := by
  unfold success at h
  unfold active
  rw [two_mul, Real.exp_add]
  split at h
  next he =>
    subst r
    simp only [Nat.sub_zero, Nat.zero_sub]
    have hb := h.bound (by omega) (Nat.lt_succ_self n)
    rw [show n+1-w = n-w+1 by omega]
    refine (window_col M Y (n-w) n).trans (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr hD)) (window_nonneg _ _ _)
  next he =>
    obtain ⟨hy,hx⟩ := h
    have hb := hy.bound (by omega) (by omega)
    rw [window_adjoint, ← window_adjoint (addRow Mᴴ (star Y))] at hb
    have hc := hx.bound (by omega) (by omega)
    rw [show n+1-(r-1)-w = n-r-w+1+1 by omega,
      show n+1-(r-1) = n-r+1+1 by omega, mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)

/-- Expose a principal extension. The failure choice s = r+1 has
no cost and is always allowed. A successful step takes s = r−1,
truncated at zero. -/
def Step (M : Mat n n) (N : Mat (n+1) (n+1)) (w r s : ℕ) (D : ℝ) : Prop :=
  N.submatrix Fin.succ Fin.succ = M ∧
    (s = r+1 ∨ s = r-1 ∧ success M (column N) (N 0) w r D)

theorem Step.up {M : Mat n n} {N : Mat (n+1) (n+1)} (h : Step M N w r s D) :
    s ≤ r+1 := by rcases h.2 with hs | ⟨hs,_⟩ <;> omega

theorem Step.bound {M : Mat n n} {N : Mat (n+1) (n+1)} (h : Step M N w r s D)
    (hD : 0 ≤ D) (hw : 0 < w) (hr : r+w ≤ n) :
    active M w r ≤ Real.exp (2*D) * active N w s := by
  have he : expose M (column N) (N 0) = N := by
    rw [← h.1]
    exact expose_submatrix N
  rcases h.2 with hs | ⟨hs,hg⟩
  · subst s
    have ht := window_expose M (column N) (N 0) (n-r-w) (n-r)
    rw [he] at ht
    rw [active,active,Nat.succ_sub_succ_eq_sub]
    exact ht.trans (le_mul_of_one_le_left (window_nonneg _ _ _)
      (Real.one_le_exp_iff.mpr (by positivity)))
  · rw [hs, ← he]
    exact hg.bound hD hw hr

theorem Step.advance {M : Mat n n} {N : Mat (n+1) (n+1)} (h : Step M N w r s D)
    (hD : 0 ≤ D) (hw : 0 < w) (hr : r+w ≤ n) (ha : 0 < active M w r) :
    s+w ≤ n+1 ∧ 0 < active N w s ∧ cost N w s ≤ cost M w r + D := by
  have hb := h.bound hD hw hr
  have hp := pos_of_mul_pos_right (ha.trans_le hb) (Real.exp_pos _).le
  have hl := Real.log_le_log ha hb
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hl
  refine ⟨by have := h.up; omega,hp,?_⟩
  unfold cost
  linarith

end SpectralEdge.SingularUpdate
end
