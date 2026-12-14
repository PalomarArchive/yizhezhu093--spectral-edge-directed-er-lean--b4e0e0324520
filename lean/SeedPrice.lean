module

public import SeedRate
public import BottomCost

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

variable {j : ℕ} {b B : ℝ} {z : ℂ}

theorem start_price (ha : 0 < a) (hK : 1 ≤ K) (hB : 0 < B)
    (hL : 1 ≤ log n) (hj : 0 < j) (hj' : (j:ℝ) ≤ log n ^ 2)
    (hb : b ≤ exp (-(endRate a K B z * Real.sqrt n))) :
    b * exp (exponent a K * log ((n:ℝ)/j)^5) * (ratio a K B z n j)^j ≤ 1/n := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hL
    linarith
  have hn₀ : 0 < n := Nat.cast_pos.mp hn
  have hj₀ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hh : log ((n:ℝ)/j) ≤ log n :=
    log_le_log (by positivity) (div_le_self hn.le hj₀)
  have h₁ := accumulated ha hK hB z hL hj₀ hj' hh
  have h₂ := Bottom.log_power (show (1:ℝ) ≤ n by exact_mod_cast hn₀) 8
  norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h₂
  have h₃ : 0 ≤ 2 + loss a K B z + exponent a K := by
    have he := (scale_pos ha hK).2
    have hk : 0 < K := by linarith
    unfold loss
    positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
    (pow_nonneg (show 0 ≤ ratio a K B z n j from (exp_pos _).le) j))
  rw [ratio,← exp_nat_mul,← exp_add,← exp_add,one_div,← show exp (-log n) = (n:ℝ)⁻¹ by rw [exp_neg,exp_log hn], exp_le_exp]
  unfold endRate
  linarith [mul_le_mul_of_nonneg_left h₂ h₃]

end SpectralEdge.Spread
end
