module

public import SpreadScale

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

theorem scale_pos (ha : 0 < a) (hK : 1 ≤ K) :
    0 < rate a K ∧ 0 < exponent a K := by
  have h : 0 < rate a K := by linarith [rate_ge ha hK]
  exact ⟨h, by unfold exponent; positivity⟩

theorem shift_gain (hk : 0 < k) (hL : 1 ≤ L)
    (ha : 0 < a) (ha' : a ≤ 1) (hK : 1 ≤ K)
    (hg : a*k ≤ 64*rate a K * L^3 * (m-k)) :
    rate a K * L ≤ exponent a K * (L^5 - (L - log (m/k))^5) := by
  set D := rate a K
  have hD := rate_ge ha hK
  change 3 ≤ D at hD
  have hd : 0 < D := by linarith
  have hl : 0 < L := by linarith
  let b := a/(64*D*L^3)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity),one_mul]
    have h := one_le_pow₀ hL (n := 3)
    nlinarith
  have he : 1+b ≤ m/k := by
    rw [le_div_iff₀ hk,add_mul,one_mul,← le_sub_iff_add_le']
    unfold b
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have he' : b/2 ≤ log (m/k) := by
    apply le_trans _ (Real.log_le_log (by positivity) he)
    have ht := Real.log_le_sub_one_of_pos (show 0 < (1+b)⁻¹ by positivity)
    rw [Real.log_inv] at ht
    have hs : (1+b)⁻¹ ≤ 1-b/2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    linarith
  have hpow : (L-log (m/k))^5 ≤ (L-b/2)^5 :=
    (show Odd (5:ℕ) from by decide).strictMono_pow.monotone (by linarith)
  have hp : (L-b/2)^5 ≤ (L-b/2)*L^4 := by
    have hx : 0 ≤ L-b/2 := by linarith
    rw [show (L-b/2)^5 = (L-b/2)*(L-b/2)^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) _) hx
  have hf : D*L = exponent a K * (b/2*L^4) := by
    change D*L = 128*D^2/a * (b/2*L^4)
    unfold b
    field_simp
    ring
  rw [hf]
  apply mul_le_mul_of_nonneg_left _ (scale_pos ha hK).2.le
  linarith

end SpectralEdge.Spread
end
