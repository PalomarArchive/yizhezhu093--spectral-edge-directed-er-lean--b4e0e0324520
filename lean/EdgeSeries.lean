module

public import EdgeDisk
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
## The finite trace correction

Multiply q(z)=∏ᵢ(1-λᵢz) by the exponential of the first m centered
power sums, weighted by z^k/k.  The differential identity below follows
from a finite geometric sum; it never divides by q, even at an eigenvalue.
-/

@[expose] public section

namespace SpectralEdge.EdgeSeries
open Finset EdgeDisk Filter Metric
noncomputable section

variable {n : ℕ}

def q (a : Fin n → ℂ) (z : ℂ) := ∏ i, (1 - a i*z)

def power (d : ℝ) (a : Fin n → ℂ) (k : ℕ) := (∑ i, (a i)^(k+1)) - (d:ℂ)^(k+1)

def logPart (d : ℝ) (a : Fin n → ℂ) (m : ℕ) (z : ℂ) :=
  ∑ k ∈ range m, power d a k * z^(k+1) / ((k:ℂ)+1)

def correct (d : ℝ) (a : Fin n → ℂ) (m : ℕ) (z : ℂ) :=
  q a z * Complex.exp (logPart d a m z)

def gauge (d R : ℝ) (a : Fin n → ℂ) (m : ℕ) :=
  ∑ k ∈ range m, ‖power d a k‖ * R^(k+1)

private def geo (b : ℂ) (m : ℕ) (z : ℂ) := b * ∑ k ∈ range m, (b*z)^k

private theorem geo_cancel (b : ℂ) (m : ℕ) (z : ℂ) :
    (1 - b*z) * geo b m z = b - z^m * b^(m+1) := by
  unfold geo
  rw [mul_left_comm, mul_neg_geom_sum, mul_pow, pow_succ]
  ring

private theorem derivative_single (d : ℝ) (a : Fin n → ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => power d a k * w^(k+1) / ((k:ℂ)+1))
      (power d a k * z^k) z := by
  have hp : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have h := (((hasDerivAt_id' z).pow (k+1)).const_mul (power d a k)).div_const ((k:ℂ)+1)
  convert h using 1
  push_cast
  field_simp

private theorem derivative_part (d : ℝ) (a : Fin n → ℂ) (m : ℕ) (z : ℂ) :
    HasDerivAt (logPart d a m) ((∑ i, geo (a i) m z) - geo d m z) z := by
  have h := HasDerivAt.fun_sum (u := range m) (fun k _ => derivative_single d a k z)
  have he : (∑ k ∈ range m, power d a k * z^k) =
      (∑ i, geo (a i) m z) - geo d m z := by
    simp only [power, sub_mul, sum_sub_distrib, sum_mul, geo, mul_sum, mul_pow]
    rw [sum_comm]
    congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      ring
    · refine sum_congr rfl fun k _ => ?_
      ring
  rw [← he]
  exact h

theorem diff_exp (d : ℝ) (a : Fin n → ℂ) (m : ℕ) :
    Differentiable ℂ (fun z => Complex.exp (logPart d a m z)) :=
  fun z => (derivative_part d a m z).cexp.differentiableAt

private def others (a : Fin n → ℂ) (i : Fin n) (z : ℂ) :=
  ∏ j ∈ univ.erase i, (1 - a j*z)

private theorem q_deriv (a : Fin n → ℂ) (z : ℂ) :
    HasDerivAt (q a) (∑ i, others a i z * (-a i)) z := by
  have hf (i : Fin n) : HasDerivAt (fun w => 1 - a i*w) (-a i) z := by
    have h1 : HasDerivAt (fun w : ℂ => 1 - a i * w) (0 - a i * 1) z :=
      (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id' z).const_mul (a i))
    simpa using h1
  have hprod := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hf i)
  unfold q
  convert hprod using 1
  exact Finset.sum_congr rfl fun i _ => by simp only [others, smul_eq_mul, mul_comm]

private def remainder (a : Fin n → ℂ) (m : ℕ) (z : ℂ) :=
  ∑ i, others a i z * (-(a i)^(m+1))

private theorem combined (a : Fin n → ℂ) (m : ℕ) (z : ℂ) :
    (∑ i, others a i z * (-a i)) + q a z * ∑ i, geo (a i) m z = z^m * remainder a m z := by
  rw [mul_sum, ← sum_add_distrib, remainder, mul_sum]
  apply sum_congr rfl
  intro i _
  have hq : q a z = others a i z * (1 - a i*z) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [hq,mul_assoc,geo_cancel]
  ring

/-- The high-order identity for the corrected determinant. -/
theorem high_order (d : ℝ) (a : Fin n → ℂ) (m : ℕ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z, EdgeDisk.residual d (correct d a m) z = z^m * G z := by
  let G (z : ℂ) := ((1 - d*z) * remainder a m z + q a z * (d:ℂ)^(m+1)) *
    Complex.exp (logPart d a m z)
  refine ⟨G,?_,?_⟩
  · have h := diff_exp d a m
    unfold G
    apply Differentiable.mul _ h
    unfold remainder others q
    fun_prop
  · intro z
    have hh := (q_deriv a z).mul (derivative_part d a m z).cexp
    have hc : deriv (correct d a m) z =
        (∑ i, others a i z * (-a i)) * Complex.exp (logPart d a m z) +
        q a z * (Complex.exp (logPart d a m z) * ((∑ i, geo (a i) m z) - geo d m z)) :=
      hh.deriv
    rw [EdgeDisk.residual,hc]
    unfold G correct
    have h1 := combined a m z
    have h2 := geo_cancel (d:ℂ) m z
    linear_combination (1 - d*z) * Complex.exp (logPart d a m z) * h1 -
      q a z * Complex.exp (logPart d a m z) * h2

theorem norm_logPart (d : ℝ) (a : Fin n → ℂ) (m : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖logPart d a m z‖ ≤ gauge d R a m := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro k _
  rw [norm_div,norm_mul,norm_pow]
  have h : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
    rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  rw [h]
  refine le_trans (div_le_self (by positivity) (by simp)) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

theorem eventually_simple {d r R : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hd' : 1 < d*r) (hR : r < R) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ a : Fin n → ℂ,
      (∀ z, ‖z‖ ≤ R → ‖q a z‖ ≤ B) → gauge d R a m ≤ B →
      Set.InjOn (correct d a m) (closedBall 0 r) ∧
      ∀ z, ‖z‖ ≤ r → deriv (correct d a m) z ≠ 0 := by
  filter_upwards [EdgeDisk.simple hd hr hd' hR (B * Real.exp B)] with m hm
  intro n a hq hg
  refine hm _ (Differentiable.mul (fun z => (q_deriv a z).differentiableAt) (diff_exp d a m)) ?_
    ?_ (high_order d a m)
  · change q a 0 * Complex.exp (logPart d a m 0) = 1
    simp [q,logPart]
  · intro z hz
    change ‖q a z * Complex.exp (logPart d a m z)‖ ≤ _
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_mul (hq z hz) (Real.exp_le_exp.mpr
      ((Complex.re_le_norm _).trans ((norm_logPart d a m hz).trans hg)))
      (Real.exp_pos _).le ((norm_nonneg _).trans (hq z hz))

end
end SpectralEdge.EdgeSeries
