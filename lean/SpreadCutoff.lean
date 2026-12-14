module

public import Spread
public import BottomCost

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

def cutoff (a K y : ℝ) := exp (-((2 + exponent a K * 3840) * Real.sqrt y))

theorem sufficient {j : ℕ} (ha : 0 < a) (hK : 1 ≤ K) (hj : 0 < j) (hn : j ≤ n) :
    large n j a K (cutoff a K (n/j)) ((j:ℝ)/n) := by
  have hn' := hj.trans_le hn
  have hy : (1:ℝ) ≤ n/(j:ℝ) :=
    (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hn)
  have h₁ := Bottom.log_power hy 1
  have h₂ := Bottom.log_power hy 5
  norm_num [Nat.factorial] at h₁ h₂
  unfold large cutoff
  rw [← Real.exp_add, ← Real.exp_log (show 0 < (j:ℝ)/n by positivity)]
  apply Real.exp_le_exp.mpr
  rw [show log ((j:ℝ)/n) = -log (n/(j:ℝ)) by rw [← Real.log_inv,inv_div]]
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left h₂ (scale_pos ha hK).2.le]

end SpectralEdge.Spread
end
