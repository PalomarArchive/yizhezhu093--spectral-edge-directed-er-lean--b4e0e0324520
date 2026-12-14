module

public import SVCompress

/-! ## Singular-value window update

All indices are zero-based. For a window [k, ℓ) use the triangular
compression with σᵢ replaced by min(σᵢ,σₖ) on the leading ℓ directions.
The product of the first k+1 singular values of the compression is
bounded separately. The remaining factors are at most the corresponding
singular values of the enlarged matrix, giving the window update.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {n m k ℓ : ℕ}

def window (M : Mat n m) (k ℓ : ℕ) := ∏ i ∈ Ico k ℓ, singular M i ^ 2

theorem window_nonneg (M : Mat n m) (k ℓ : ℕ) : 0 ≤ window M k ℓ :=
  prod_nonneg fun _ _ => sq_nonneg _

def cap (M : Mat n m) (k ℓ : ℕ) (i : Fin ℓ) := min (singular M k) (singular M i)

private theorem cap_le (M : Mat n m) (k : ℕ) (i : Fin ℓ) :
    cap M k ℓ i ^ 2 ≤ singular M k ^ 2 :=
  pow_le_pow_left₀ (le_min (singular_nonneg M k) (singular_nonneg M i))
    (min_le_left _ _) 2

private theorem cap_value (M : Mat n m) (k : ℕ) (h : ℓ ≤ m) (i : Fin ℓ) :
    cap M k ℓ i ^ 2 ≤ value M (Fin.castLE h i) := by
  rw [← sv_sq, ← singular_fin]
  exact pow_le_pow_left₀ (le_min (singular_nonneg M k) (singular_nonneg M i))
    (min_le_right _ _) 2

private theorem cap_prod (M : Mat n m) (hk : k ≤ ℓ) :
    (∏ i, cap M k ℓ i ^ 2) = (singular M k ^ 2)^k * window M k ℓ := by
  let f (i : ℕ) := min (singular M k) (singular M i) ^ 2
  change (∏ i : Fin ℓ, f i) = _
  rw [Fin.prod_univ_eq_prod_range, ← Finset.prod_range_mul_prod_Ico f hk]
  congr 1
  · have h (i) (hi : i ∈ range k) : f i = singular M k ^ 2 := by
      unfold f
      rw [min_eq_left (singular_antitone M (mem_range.mp hi).le)]
    rw [prod_congr rfl h, prod_const, card_range]
  · apply prod_congr rfl
    intro i hi
    exact congrArg (fun t : ℝ => t ^ 2) (min_eq_right (singular_antitone M (mem_Ico.mp hi).1))

private theorem initial_bound (M : Mat n m) (X : Vec m) (h : ℓ ≤ m) (hk : k ≤ ℓ) :
    window (triangle M X h (cap M k ℓ)) 0 (k+1) ≤
      (energy X + singular M k ^ 2) * (singular M k ^ 2)^k := by
  let T := triangle M X h (cap M k ℓ)
  have htop : singular T 0 ^ 2 ≤ energy X + singular M k ^ 2 := by
    have hc := bound_top (cap M k ℓ) (cap_le M k) (compressed h (X ᵥ* basis M))
    rw [compressed_energy, row_energy] at hc
    simpa only [T, triangle, ← singular_fin, Fin.val_zero] using hc
  have hrest : window T 1 (k+1) ≤ (singular M k ^ 2)^k := by
    calc
      _ ≤ ∏ _i ∈ Ico 1 (k+1), singular M k ^ 2 := by
        apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        intro i hi
        let j : Fin (ℓ+1) := ⟨i, by have := mem_Ico.mp hi; omega⟩
        have hc := bound_rest (cap M k ℓ) (cap_le M k) (compressed h (X ᵥ* basis M))
          j (mem_Ico.mp hi).1
        rw [← singular_fin] at hc
        exact hc
      _ = _ := by simp
  rw [window,prod_eq_prod_Ico_succ_bot (Nat.succ_pos _)]
  exact mul_le_mul htop hrest (window_nonneg _ _ _) (add_nonneg (energy_nonneg _) (sq_nonneg _))

private theorem tail_bound (M : Mat n m) (X : Vec m) (h : ℓ < m) (k : ℕ)
    (hp : 0 < energy (projection M ℓ *ᵥ star X)) :
    window (triangle M X h.le (cap M k ℓ)) (k+1) (ℓ+1) ≤
      window (addRow M X) (k+1) (ℓ+1) := by
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro i hi
  let j : Fin (ℓ+1) := ⟨i,(mem_Ico.mp hi).2⟩
  have hc := triangle_le M X h (cap M k ℓ) hp (cap_value M k h.le) j
  rw [← singular_fin, ← singular_fin] at hc
  exact pow_le_pow_left₀ (singular_nonneg _ _) hc 2

/-- Product form of Sah et al., Proposition 10.1. The inequality does
not require distinct singular values or any genericity assumption on
the added row. It remains valid even when one of the products vanishes. -/
theorem product_update (M : Mat n m) (X : Vec m) (hk : k < ℓ) (h : ℓ < m) :
    energy (projection M ℓ *ᵥ star X) * window M k ℓ ≤
      (energy X + singular M k ^ 2) * window (addRow M X) (k+1) (ℓ+1) := by
  have hr := mul_nonneg (add_nonneg (energy_nonneg X) (sq_nonneg (singular M k)))
    (window_nonneg (addRow M X) (k+1) (ℓ+1))
  rcases (energy_nonneg (projection M ℓ *ᵥ star X)).eq_or_lt with he | hp
  · rw [← he, zero_mul]
    exact hr
  rcases (singular_nonneg M k).eq_or_lt with he | ha
  · rw [window, prod_eq_prod_Ico_succ_bot hk, ← he, zero_pow (by decide : 2 ≠ 0),
      zero_mul, mul_zero]
    exact mul_nonneg (add_nonneg (energy_nonneg _) le_rfl) (window_nonneg _ _ _)
  let T := triangle M X h.le (cap M k ℓ)
  have hdet : window T 0 (ℓ+1) =
      energy (projection M ℓ *ᵥ star X) * ((singular M k ^ 2)^k * window M k ℓ) := by
    rw [window, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    simp_rw [singular_fin]
    rw [triangle_prod, cap_prod M hk.le]
  have he : window T 0 (ℓ+1) = window T 0 (k+1) * window T (k+1) (ℓ+1) :=
    (prod_Ico_consecutive _ (Nat.zero_le _) (Nat.succ_le_succ hk.le)).symm
  apply le_of_mul_le_mul_left _ (pow_pos (sq_pos_of_pos ha) k)
  rw [mul_left_comm, ← hdet, he, ← mul_assoc, mul_comm ((singular M k ^ 2)^k)]
  exact mul_le_mul (initial_bound M X h.le hk.le) (tail_bound M X h k hp)
    (window_nonneg _ _ _) (mul_nonneg (add_nonneg (energy_nonneg _) (sq_nonneg _))
      (pow_nonneg (sq_nonneg _) _))

end SpectralEdge.SingularUpdate
end
