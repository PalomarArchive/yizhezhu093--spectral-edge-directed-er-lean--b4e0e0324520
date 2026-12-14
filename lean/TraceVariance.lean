module

public import TracePairs

/-! # A fixed-order variance bound without a Poisson approximation -/

@[expose] public section

namespace SpectralEdge.TraceLimit
open Bernoulli MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

variable {k n : ℕ} [NeZero k] {d : ℝ}

theorem pair_bad (hd : 0 ≤ d) (k : ℕ) [NeZero k] :
    ∀ᶠ n : ℕ in atTop, (∑ u : Fin k → Fin n, ∑ v : Fin k → Fin n,
      bad d (both k) (join u v)) ≤ 1 := by
  filter_upwards [bad_bound hd (both k)] with n hn
  rw [← (joinEquiv k n).sum_comp, Fintype.sum_prod_type] at hn
  exact hn

private theorem shift_cost (d : ℝ) (u : Fin k → Fin n) :
    (∑ v : Fin k → Fin n, if v ∈ shifts u then weight d (step k) u else 0) ≤
      k * weight d (step k) u := by
  rw [← sum_filter, show univ.filter (fun v => v ∈ shifts u) = shifts u by ext; simp,
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shift_count u) (weight_nonneg _ _ _)

theorem second_bound (hd : 1 < d) (k : ℕ) [NeZero k] :
    ∀ᶠ n : ℕ in atTop, (∫ ω, walks k ω ^2 ∂law d n) ≤
      (∫ ω, walks k ω ∂law d n)^2 + k * (∫ ω, walks k ω ∂law d n) + 1 := by
  filter_upwards [pair_bad (zero_lt_one.trans hd).le k] with n hb
  rw [second_moment, first_moment]
  refine (sum_le_sum (fun u _ => sum_le_sum (fun v _ => joint_bound d u v))).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) hb
  · simp_rw [← mul_sum, ← sum_mul, sq]
    exact le_rfl
  · rw [mul_sum]
    exact sum_le_sum (fun u _ => shift_cost d u)

end
end SpectralEdge.TraceLimit
