module

public import TraceMean
public import TraceVariance

/-!
## First absolute moment of every fixed centered power trace

The estimates on the mean and variance have only polynomial losses
in the walk length.  For the analytic argument, no estimate uniform
in the length of the initial threshold for n is necessary.
-/

@[expose] public section

namespace SpectralEdge.TraceLimit
open MeasureTheory Bernoulli Filter Topology
noncomputable section
variable {d : ℝ}

private theorem abs_mean (n : ℕ) (f : Ω n → ℝ) (b t c : ℝ)
    (ht : 1 ≤ t) (hc : 1 ≤ c)
    (he : b = t^2) (h1 : b ≤ (∫ ω, f ω ∂law d n))
    (h2 : (∫ ω, f ω ∂law d n) ≤ b + c*t + 1)
    (hv : (∫ ω, f ω ^ 2 ∂law d n) ≤
      (∫ ω, f ω ∂law d n)^2 + c * (∫ ω, f ω ∂law d n) + 1) :
    (∫ ω, |f ω - b| ∂law d n) ≤ 3*c*t := by
  let B := c*t
  let M := ∫ ω, f ω ∂law d n
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hc ht
  have htB : t ≤ B := le_mul_of_one_le_left (by linarith) hc
  have hcB : c ≤ B := le_mul_of_one_le_right (by linarith) ht
  have hbB : c*b ≤ B^2 := by
    rw [he,show c*t^2 = B*t by unfold B; ring, sq]
    exact mul_le_mul_of_nonneg_left htB (by linarith)
  have hx : (M-b)^2 ≤ (2*B)^2 := by
    refine pow_le_pow_left₀ (sub_nonneg.mpr h1) ?_ _
    change M ≤ b+B+1 at h2
    linarith
  have hcx : c*M ≤ 3*B^2 := by
    have hM : M ≤ b+2*B := by change M ≤ b+B+1 at h2; linarith
    nlinarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ c by linarith),
      mul_le_mul_of_nonneg_right hcB (show 0 ≤ B by linarith)]
  have he2 : (∫ ω, (f ω - b)^2 ∂law d n) ≤ 8*B^2 := by
    simp_rw [sub_sq]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, f ω ^ 2 ∂law d n) - 2*M*b + b^2 ≤ 8*B^2
    change (∫ ω, f ω ^ 2 ∂law d n) ≤ M^2+c*M+1 at hv
    nlinarith
  have hp (ω : Ω n) : 2*(3*B)*|f ω-b| ≤ (f ω - b)^2 + (3*B)^2 := by
    nlinarith [sq_nonneg (|f ω-b| - 3*B), sq_abs (f ω-b)]
  have hi := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite hp
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul] at hi
  rw [mul_assoc 3 c t]
  change _ ≤ 3*B
  exact le_of_mul_le_mul_left (a := 2*(3*B)) (by nlinarith) (by linarith)

private theorem trace_abs (hd : 1 < d) (k : ℕ)
    (hvar : ∀ᶠ n : ℕ in atTop, (∫ ω, walks (k+1) ω ^2 ∂law d n) ≤
      (∫ ω, walks (k+1) ω ∂law d n)^2 + ((k+1:ℕ):ℝ) *
        (∫ ω, walks (k+1) ω ∂law d n) + 1) :
    ∀ᶠ n in atTop, (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
      3*((k:ℝ)+1)^1*(Real.sqrt d)^(k+1) := by
  have hp := zero_lt_one.trans hd
  have hs : 1 ≤ Real.sqrt d := by
    nlinarith [Real.sqrt_nonneg d,Real.sq_sqrt hp.le]
  filter_upwards [mean_bound hd (k+1), hvar] with n hm hv
  simp_rw [trace_real, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, pow_one, ← Nat.cast_succ]
  have he : d^(k+1) = ((Real.sqrt d)^(k+1))^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hp.le]
  exact abs_mean n (walks (k+1)) _ _ _ (one_le_pow₀ hs) (by simp) he hm.1 hm.2 hv

/-- An absolute first moment estimate for each fixed k. The constant
3 and loss k+1 are shared by all lengths, while the threshold in n
may depend arbitrarily on k. -/
theorem fixed_trace (hd : 1 < d) (k : ℕ) :
    ∀ᶠ n in atTop, (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
      3*((k:ℝ)+1)*(Real.sqrt d)^(k+1) := by
  simpa only [pow_one] using trace_abs hd k (second_bound hd (k+1))

theorem bounded (hd : 1 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
        C*((k:ℝ)+1)^a*(Real.sqrt d)^(k+1) :=
  ⟨3,by norm_num,1,fun k => trace_abs hd k (second_bound hd (k+1))⟩

end
end SpectralEdge.TraceLimit
