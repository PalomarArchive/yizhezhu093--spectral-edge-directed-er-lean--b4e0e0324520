module

public import BottomEpoch
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
## Cost of moving the window

The first epoch pays a projection loss only on downward steps.
The lower barrier on the height is needed only for those steps.
Increments may start below the barrier and cost nothing.
-/

@[expose] public section

namespace SpectralEdge.Bottom
open MeasureTheory Filter Topology Finset
noncomputable section

variable {n t N L H : ℕ} {K A B ε : ℝ}

/-- An exponential threshold involving √(n/r) is smaller than the
one with a ninth power of the logarithm, after changing a constant. -/
theorem log_power {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    Real.log x ^ k ≤ (2:ℝ)^k * (k.factorial:ℝ) * Real.sqrt x := by
  have hp := zero_lt_one.trans_le hx
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (Real.log x/2)
    (div_nonneg (Real.log_nonneg hx) (by norm_num : (0:ℝ) ≤ 2)) k
  rw [Real.exp_half,Real.exp_log hp,div_pow,div_div,div_le_iff₀ (by positivity),
    mul_comm (Real.sqrt x)] at h
  exact h

theorem threshold {x : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K) :
    Real.exp (-(K*((2:ℝ)^9 * (Nat.factorial 9:ℝ)))*Real.sqrt x) ≤
      Real.exp (-K * (Real.log x)^9) := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_power hx 9) hK

private theorem sqrt_step (m : ℕ) :
    1 / Real.sqrt ((m:ℝ)+1) ≤ 2 * (Real.sqrt ((m:ℝ)+1) - Real.sqrt m) := by
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt ((m:ℝ)+1))]
  nlinarith [sq_nonneg (Real.sqrt ((m:ℝ)+1)-Real.sqrt m),
    Real.sq_sqrt (show 0 ≤ (m:ℝ)+1 by positivity), Real.sq_sqrt (Nat.cast_nonneg m)]

private theorem height_step (n : ℕ) (ht : t < N) {x : ℕ} (hx : (N-t)/16 < x) :
    Real.sqrt ((n:ℝ)/x) ≤ 8 * Real.sqrt n *
      (Real.sqrt (N-t : ℕ) - Real.sqrt (N-(t+1) : ℕ)) := by
  let m := N-(t+1)
  have hm : N-t = m+1 := by unfold m; omega
  have hmx : ((m:ℝ)+1) ≤ 16*(x:ℝ) := by exact_mod_cast (show m+1 ≤ 16*x by omega)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have h1 : Real.sqrt ((n:ℝ)/x) ≤ Real.sqrt (16*(n:ℝ)/(m+1)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hx' (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hmx (Nat.cast_nonneg (α := ℝ) n)]
  have h2 := mul_le_mul_of_nonneg_left (sqrt_step m) (show 0 ≤ 4*Real.sqrt n by positivity)
  rw [hm,Nat.cast_succ]
  apply h1.trans
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by norm_num]
  change 4*Real.sqrt n/Real.sqrt ((m:ℝ)+1) ≤
    8*Real.sqrt n*(Real.sqrt ((m:ℝ)+1)-Real.sqrt m)
  convert h2 using 1 <;> ring

/-- X records the window height and Y the *unnormalized* sum of
minus logarithms in that window. The first alternative includes the
forced upward steps, for which interlacing alone suffices. -/
theorem first_cost (n N : ℕ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (h : ∀ t < N, Y (t+1) ≤ Y t ∨
      ((N-t)/16 < X t ∧ Y (t+1) ≤ Y t + A + K * Real.sqrt ((n:ℝ)/X t))) :
    Y N ≤ Y 0 + A*N + 8*K*Real.sqrt n*Real.sqrt N := by
  let C := 8*K*Real.sqrt n
  have hC : 0 ≤ C := by unfold C; positivity
  have he (t : ℕ) (ht : t < N) : Y (t+1) + C*Real.sqrt (N-(t+1) : ℕ) ≤
      Y t + C*Real.sqrt (N-t : ℕ) + A := by
    rcases h t ht with hh | ⟨hx,hh⟩
    · have hs : Real.sqrt (N-(t+1) : ℕ) ≤ Real.sqrt (N-t : ℕ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      linarith only [hA,hh,mul_le_mul_of_nonneg_left hs hC]
    · have hs := mul_le_mul_of_nonneg_left (height_step n ht hx) hK
      unfold C
      linarith only [hh,hs]
  have hi (t : ℕ) (ht : t ≤ N) : Y t + C*Real.sqrt (N-t : ℕ) ≤
      Y 0 + A*t + C*Real.sqrt N := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), he t ht]
  simpa [C] using hi N le_rfl

theorem full_cost (n N H : ℕ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (h : ∀ t < N, Y (t+1) ≤ Y t ∨
      ((N-t)/16 < X t ∧ Y (t+1) ≤ Y t + A + K * Real.sqrt ((n:ℝ)/X t)))
    (h2 : ∀ t < H, Y (N+t+1) ≤ Y (N+t) + B * Real.sqrt n) :
    Y (N+H) ≤ Y 0 + A*N + 8*K*Real.sqrt n*Real.sqrt N + H*B*Real.sqrt n := by
  induction H with
  | zero => simpa using first_cost n N hA hK X Y h
  | succ H ih =>
    have hv := ih fun t ht => h2 t (by omega)
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [hv,h2 H (Nat.lt_succ_self H)]

/-- The term from the height-dependent threshold is O(εn)
already when N ≤ ε² n. -/
theorem scale_cost (he : 0 ≤ ε) (hN : (N:ℝ) ≤ ε^2*n) :
    Real.sqrt n * Real.sqrt N ≤ ε*n := by
  have h := Real.sqrt_le_sqrt hN
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq he] at h
  apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
  rw [mul_left_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg n)]

end
end SpectralEdge.Bottom
