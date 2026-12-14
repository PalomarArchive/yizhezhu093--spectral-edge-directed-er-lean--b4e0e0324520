module

public import SpreadBudget

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

theorem count_gain {t b : ℝ} (ha : 0 < a) (ht : 0 < t) (hK : 1 ≤ K)
    (hk : 0 < k) (hL : 1 ≤ L) (he : L = log (n/k))
    (hb : b ≤ t * exp (-(rate a K * L)))
    (hc : a*t*(k/(2*L^2)) ≤ n*b + t * (2*(rate a K * L)*(m-k) +
      2*exp (-(rate a K * L))*(K*n))) :
    a*k ≤ 64*rate a K*L^3*(m-k) := by
  have hs := tiny_card ha hK hk hL he
  have hn := Nat.cast_nonneg n (α := ℝ)
  have h₁ := mul_le_mul_of_nonneg_left hb hn
  have h₂ := mul_le_mul_of_nonneg_left hK
    (show 0 ≤ (n:ℝ)*t*exp (-(rate a K * L)) by positivity)
  have h₃ : a*t*k/(2*L^2) ≤ t*(2*rate a K*L*(m-k) +
        3*K*n*exp (-(rate a K*L))) := by
    rw [mul_div_assoc]
    linarith
  have hl : 0 < L := by linarith
  rw [div_le_iff₀ (by positivity)] at h₃
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left hs ht.le, mul_pos ht (mul_pos ha hk)]

end SpectralEdge.Spread
end
