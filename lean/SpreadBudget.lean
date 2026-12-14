module

public import SpreadScale

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

theorem tiny_card (ha : 0 < a) (hK : 1 ≤ K) (hk : 0 < k)
    (hL : 1 ≤ L) (he : L = log (n/k)) :
    64 * K * n * exp (-(rate a K * L)) * L^2 ≤ a*k := by
  have hn : (n:ℝ) ≠ 0 := by
    intro hn
    rw [hn,zero_div,Real.log_zero] at he
    linarith
  have hp : 0 < (n:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  have h := tiny ha hK hL
  rw [sub_eq_add_neg, exp_add,show exp L = n/k by rw [he, exp_log (by positivity)]] at h
  convert mul_le_mul_of_nonneg_right h hk.le using 1
  field_simp

/-- Aggregated degree cost of the next layer. No bound on the maximum
degree is needed. -/
theorem degree_charge {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    (D : ℝ) (hD : 0 ≤ D) :
    ∑ i ∈ S, d i ≤ 2 * D * S.card + exp (-D) * ∑ i ∈ S, exp (d i) := by
  rw [mul_sum, show 2*D*(S.card:ℝ) = ∑ _i ∈ S, 2*D by simp [mul_comm],
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← exp_add]
  by_cases h : d i ≤ 2*D
  · linarith [Real.exp_pos (-D+d i)]
  have h₁ := Real.add_one_le_exp (-D+d i)
  linarith

end SpectralEdge.Spread
end
