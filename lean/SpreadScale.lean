module

public import Bernoulli

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

def rate (a K : ℝ) := 3 + 64*K/a
def exponent (a K : ℝ) := 128*(rate a K)^2/a

theorem rate_ge (ha : 0 < a) (hK : 1 ≤ K) : 3 ≤ rate a K := by
  have : 0 < K := by linarith
  unfold rate
  exact le_add_of_nonneg_right (by positivity)

theorem tiny (ha : 0 < a) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    64 * K * L^2 * Real.exp (L - rate a K * L) ≤ a := by
  have ha' : 0 < K := by linarith
  have h : 0 < 64*K/a := by positivity
  have h₁ : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h₂ := mul_le_mul_of_nonneg_left hL h.le
  have h₃ : 64*K/a ≤ Real.exp (64*K/a * L) := by linarith [Real.add_one_le_exp (64*K/a*L)]
  rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
  have h₄ := mul_le_mul h₃ (pow_le_pow_left₀ (by linarith : 0 ≤ L) h₁ 2)
    (sq_nonneg _) (Real.exp_pos _).le
  have h₅ := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos L).le
  rw [sq (Real.exp L), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show 64*K/a*L + (L+L) + L = rate a K * L by unfold rate; ring] at h₅
  convert mul_le_mul_of_nonneg_left h₅ ha.le using 1
  field_simp

end SpectralEdge.Spread
end
