module

public import SVProduct

/-! ## Logarithmic update for a moving window

This is the zero-based version of Sah et al., Proposition 10.1, with
an arbitrary positive normalization N. Use the nonlogarithmic theorem
`product_update` when the old product or projection vanishes. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {m n k ℓ : ℕ}

def height (N : ℕ) (M : Mat n m) (k ℓ : ℕ) : ℝ :=
  -(∑ i ∈ Ico k ℓ, Real.log (singular M i)) / N

def penalty (N : ℕ) (M : Mat n m) (X : Vec m) (k ℓ : ℕ) : ℝ :=
  Real.log ((energy X + singular M k ^ 2) / energy (projection M ℓ *ᵥ star X)) / (2 * N)

theorem window_pos_iff (M : Mat n m) (k ℓ : ℕ) :
    0 < window M k ℓ ↔ ∀ i ∈ Ico k ℓ, 0 < singular M i := by
  constructor
  · intro h i hi
    have he := Finset.prod_ne_zero_iff.mp (show (∏ j ∈ Ico k ℓ, singular M j ^ 2) ≠ 0
      from h.ne') i hi
    exact (singular_nonneg M i).lt_of_ne (fun e => he (by rw [← e]; norm_num))
  · intro h
    exact Finset.prod_pos fun i hi => sq_pos_of_pos (h i hi)

theorem log_window (M : Mat n m) (h : 0 < window M k ℓ) :
    Real.log (window M k ℓ) = 2 * ∑ i ∈ Ico k ℓ, Real.log (singular M i) := by
  rw [window, Real.log_prod (Finset.prod_ne_zero_iff.mp h.ne'), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.log_pow]

theorem positive_update (M : Mat n m) (X : Vec m) (hk : k < ℓ) (h : ℓ < m)
    (hw : 0 < window M k ℓ) (hp : 0 < energy (projection M ℓ *ᵥ star X)) :
    0 < energy X + singular M k ^ 2 ∧ 0 < window (addRow M X) (k+1) (ℓ+1) := by
  have hu := (mul_pos hp hw).trans_le (product_update M X hk h)
  exact ⟨pos_of_mul_pos_left hu (window_nonneg _ _ _),
    pos_of_mul_pos_right hu (add_nonneg (energy_nonneg _) (sq_nonneg _))⟩

/-- A finite old height and a nonzero projected row imply a finite new
height; the increase is at most the stated logarithmic penalty. -/
theorem log_update (M : Mat n m) (X : Vec m) (hk : k < ℓ) (h : ℓ < m)
    (hw : 0 < window M k ℓ) (hp : 0 < energy (projection M ℓ *ᵥ star X))
    {N : ℕ} (hN : 0 < N) :
    height N (addRow M X) (k+1) (ℓ+1) ≤ height N M k ℓ + penalty N M X k ℓ := by
  obtain ⟨ha,hb⟩ := positive_update M X hk h hw hp
  have hh := Real.log_le_log (mul_pos hp hw) (product_update M X hk h)
  rw [Real.log_mul hp.ne' hw.ne', Real.log_mul ha.ne' hb.ne',
    log_window M hw, log_window _ hb] at hh
  rw [height, height, penalty, Real.log_div ha.ne' hp.ne']
  have hpos : (0:ℝ) < N := by positivity
  rw [← div_div, ← add_div, div_le_div_iff_of_pos_right hpos]
  linarith only [hh]

/-- Interlacing in zero-padded notation. -/
theorem interlace (M : Mat n m) (X : Vec m) (i : ℕ) :
    singular (addRow M X) (i+1) ≤ singular M i ∧ singular M i ≤ singular (addRow M X) i := by
  constructor
  · by_cases h : i+1 < m
    · rw [singular, dif_pos h, singular, dif_pos (by omega : i < m)]
      exact sv_interlace M X _ _ (by simp)
    rw [singular, dif_neg h]
    exact singular_nonneg _ _
  · by_cases h : i < m
    · rw [singular, dif_pos h, singular, dif_pos h]
      exact sv_addRow M X _
    rw [singular, dif_neg h]
    exact singular_nonneg _ _

end SpectralEdge.SingularUpdate
end
