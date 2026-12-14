module

public import SpreadForce

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {j : ℕ} {t b : ℝ}
  {x : Fin n → ℝ} {R : Finset (Fin n)}

theorem start (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ 1)
    (h : 2*(j:ℝ) ≤ ∑ i, x i ^ 2) (hb : n*t^2 ≤ j) : j ≤ (level x t).card := by
  have h₁ : ∑ i ∈ level x t, x i ^ 2 ≤ (level x t).card := by
    simpa using (sum_le_sum (s := level x t)
      (fun i _ => pow_le_one₀ (hx i) (hu i) (n := 2)))
  have h₂ : ∑ i ∈ univ \ level x t, x i ^ 2 ≤ (n:ℝ)*t^2 := by
    calc
      _ ≤ ∑ _i ∈ univ \ level x t, t^2 := sum_le_sum fun i hi =>
        pow_le_pow_left₀ (hx i) (not_le.mp (mt in_level.mpr (mem_sdiff.mp hi).2)).le _
      _ ≤ ∑ _i : Fin n, t^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      _ = _ := by simp
  rw [← sum_sdiff (subset_univ (level x t))] at h
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith)

theorem from_squared (f : Fin n → E) (hb : 0 < b)
    (h : ∑ i ∈ R, ‖f i‖^2 ≤ n*b^2) : ∑ i ∈ R, ‖f i‖ ≤ n*b := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq R
    (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow, sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ : (R.card:ℝ) ≤ n := by exact_mod_cast (show R.card ≤ n by simpa using card_le_univ R)
  apply le_of_sq_le_sq _ (by positivity)
  apply h₁.trans
  exact (mul_le_mul h₂ h (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (by ring)

end SpectralEdge.Spread
end
