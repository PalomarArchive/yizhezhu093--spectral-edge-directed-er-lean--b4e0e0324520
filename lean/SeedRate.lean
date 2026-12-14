module

public import SpreadCutoff

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

def loss (a K B : ℝ) (z : ℂ) := 1 + (1+(1+‖z‖)*K)/a + B

def endRate (a K B : ℝ) (z : ℂ) :=
  (2 + loss a K B z + exponent a K) * ((2:ℝ)^8 * 40320)

def ratio (a K B : ℝ) (z : ℂ) (n j : ℕ) :=
  exp (B*(j:ℝ)^3 + log n + (1+(1+‖z‖)*K)/a)

variable {z : ℂ} {B : ℝ} {j : ℕ}

theorem ratio_gt (ha : 0 < a) (hn : 0 < n) (B : ℝ) (j : ℕ) (z : ℂ) :
    exp (B*(j:ℝ)^3) * ((1+(1+‖z‖)*K)*n) < a*ratio a K B z n j := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h := Real.add_one_le_exp ((1+(1+‖z‖)*K)/a)
  have hu : 1+(1+‖z‖)*K < a*exp ((1+(1+‖z‖)*K)/a) := by
    rw [mul_comm a (exp _),←div_lt_iff₀ ha]
    linarith
  unfold ratio
  rw [exp_add,exp_add,exp_log hn']
  convert mul_lt_mul_of_pos_left hu (show 0 < exp (B*(j:ℝ)^3)*n by positivity)
    using 1 <;> ring

theorem rate_positive (ha : 0 < a) (hK : 1 ≤ K) (hB : 0 < B) (z : ℂ) :
    0 < endRate a K B z := by
  have hk : 0 < K := by linarith
  have he := (scale_pos ha hK).2
  unfold endRate loss
  positivity

theorem ratio_ge (ha : 0 < a) (hK : 1 ≤ K) (hB : 0 < B)
    (hn : 1 ≤ log n) (z : ℂ) (j : ℕ) : 1 ≤ ratio a K B z n j := by
  have hk : 0 < K := by linarith
  have hl : 0 < log n := by linarith
  exact one_le_exp_iff.mpr (by positivity)

theorem accumulated (ha : 0 < a) (hK : 1 ≤ K) (hB : 0 < B) (z : ℂ)
    (hL : 1 ≤ L) (hj : 1 ≤ r) (hj' : r ≤ L^2) {u : ℝ} (hu : u ≤ L) :
    exponent a K * u^5 + r*(B*r^3 + L + (1+(1+‖z‖)*K)/a) + L ≤
        (2 + loss a K B z + exponent a K)*L^8 := by
  have he := (scale_pos ha hK).2
  have hk : 0 < K := by linarith
  have hpos : 0 < (1+(1+‖z‖)*K)/a := by positivity
  have hu' := (show Odd (5:ℕ) from by decide).strictMono_pow.monotone hu
  have hr : 0 ≤ r := by linarith
  have h₁ := hu'.trans (pow_le_pow_right₀ hL (by decide : 5 ≤ 8))
  have h₂ : r^4 ≤ L^8 := by
    convert pow_le_pow_left₀ hr hj' 4 using 1
    ring
  have h₃ : r*L ≤ L^8 := by
    apply (mul_le_mul_of_nonneg_right hj' (by linarith : 0 ≤ L)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL (by decide)
  have h₄ := hj'.trans (pow_le_pow_right₀ hL (by decide : 2 ≤ 8))
  unfold loss
  linarith [mul_le_mul_of_nonneg_left h₁ he.le, mul_le_mul_of_nonneg_left h₂ hB.le,
    mul_le_mul_of_nonneg_left h₄ hpos.le,le_self_pow₀ hL (by decide : (8:ℕ) ≠ 0)]

end SpectralEdge.Spread
end
