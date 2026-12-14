module

public import BernMinor
public import Mathlib.Data.Nat.Choose.Bounds

/-!
## Degree-wise second moment bounds

For the centered part, distinct column sets give orthogonal minors.
The rank-one correction contains one extra column of ones. Apply
Cauchy–Schwarz to its location only, retaining orthogonality over S.
-/

@[expose] public section

namespace SpectralEdge.RandomCharpoly
open MeasureTheory Bernoulli Equiv Finset
noncomputable section

variable {n : ℕ} {d : ℝ}

def core (d : ℝ) (k : ℕ) (ω : Ω n) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin n)), minor d S S ω

def shift (d : ℝ) (k : ℕ) (ω : Ω n) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ j ∈ univ \ S, minor d S (insert j S) ω

theorem np_le (hd : 0 ≤ d) (n : ℕ) : (n:ℝ)*prob d n ≤ d := by
  by_cases hn : n = 0
  · simpa [hn] using hd
  have hnp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [mul_comm, ← le_div_iff₀ hnp]
  exact max_le (by positivity) (min_le_right _ _)

private theorem deg_le (hd : 0 ≤ d) (n k : ℕ) :
    (n.choose k:ℝ) * ((k.factorial:ℝ) * (prob d n)^k) ≤ d^k := by
  have h : (n.choose k:ℝ) * k.factorial ≤ (n:ℝ)^k := by
    rw [mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k) ▸
      Nat.descFactorial_le_pow n k
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg (prob_nonneg d n) _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (prob_nonneg d n)) (np_le hd n) k

theorem core_sq (hd : 0 ≤ d) (n k : ℕ) :
    (∫ ω, (core d k ω)^2 ∂law d n) ≤ d^k := by
  unfold core
  rw [expect_sq_sum d _ (fun S ω => minor d S S ω)
    (fun S _ T _ hst => minor_ortho d hst S T)]
  refine le_trans ?_ (deg_le hd n k)
  rw [show n.choose k = (powersetCard k (univ : Finset (Fin n))).card by
    rw [card_powersetCard,card_univ,Fintype.card_fin], ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro S hS
  have h := minor_sq d (S := S) (U := S) (by simp)
  rwa [(mem_powersetCard.mp hS).2] at h

private theorem shift_one (d : ℝ) (S : Finset (Fin n)) :
    (∫ ω, (∑ j ∈ univ \ S, minor d S (insert j S) ω)^2 ∂law d n) ≤
        (n:ℝ)^2 * (((S.card+1).factorial:ℝ) * (prob d n)^S.card) := by
  let T := (univ \ S)
  have ht : (T.card:ℝ) ≤ n := by
    simpa using (show (T.card:ℝ) ≤ Fintype.card (Fin n) from
      Nat.cast_le.mpr (card_le_univ _))
  have h (ω : Ω n) : (∑ j ∈ T, minor d S (insert j S) ω)^2 ≤
      T.card * ∑ j ∈ T, (minor d S (insert j S) ω)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ))
      (fun j => minor d S (insert j S) ω)
  apply (integral_mono Integrable.of_finite Integrable.of_finite h).trans
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  let b := ((S.card+1).factorial:ℝ) * (prob d n)^S.card
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (prob_nonneg d n) _)
  refine le_trans (b := T.card * ∑ _j ∈ T, b) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro j hj
    have hj' := (mem_sdiff.mp hj).2
    have hx : ((insert j S) \ S).card ≤ 1 := by
      apply le_trans (card_le_card (t := {j}) ?_) (by simp)
      intro i hi
      exact mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp hi).1).resolve_right
        (mem_sdiff.mp hi).2)
    have hm := minor_sq d hx
    rwa [card_insert_of_notMem hj'] at hm
  · rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _) hb

theorem shift_sq (hd : 0 ≤ d) (n k : ℕ) :
    (∫ ω, (prob d n * shift d k ω)^2 ∂law d n) ≤ (k+1:ℝ) * d^(k+2) := by
  simp only [shift, mul_pow, integral_const_mul]
  rw [expect_sq_sum d _ (fun S ω => ∑ j ∈ univ \ S, minor d S (insert j S) ω)]
  · let b := (n:ℝ)^2 * (((k+1).factorial:ℝ) * (prob d n)^k)
    apply le_trans (b := (prob d n)^2 * ∑ _S ∈ powersetCard k (univ : Finset (Fin n)), b)
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro S hS
      have h := shift_one d S
      rwa [(mem_powersetCard.mp hS).2] at h
    · rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
      unfold b
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        _ = ((k:ℝ)+1) * ((n:ℝ)*prob d n)^2 *
            ((n.choose k:ℝ) * ((k.factorial:ℝ) * (prob d n)^k)) := by ring
        _ ≤ ((k:ℝ)+1) * d^2 * d^k := by
          refine mul_le_mul ?_ (deg_le hd n k) ?_ ?_
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (mul_nonneg (Nat.cast_nonneg _) (prob_nonneg d n)) (np_le hd n) _) (by positivity)
          · have := prob_nonneg d n
            positivity
          · positivity
        _ = _ := by rw [pow_add]; ring
  · intro S _ T _ hst
    rw [expect_mul_sum d _ _ (fun j ω => minor d S (insert j S) ω)
      (fun j ω => minor d T (insert j T) ω)]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => minor_ortho d hst _ _

theorem core_shift_ortho (d : ℝ) (n k : ℕ) :
    (∫ ω, core d (k+1) ω * (prob d n * shift d k ω) ∂law d n) = 0 := by
  simp_rw [mul_left_comm (core d (k+1) _) (prob d n), integral_const_mul]
  apply mul_eq_zero_of_right
  unfold core shift
  rw [expect_mul_sum d _ _ (fun S ω => minor d S S ω)
    (fun T ω => ∑ j ∈ univ \ T, minor d T (insert j T) ω)]
  refine sum_eq_zero fun S hS => sum_eq_zero fun T hT => ?_
  have hst : S ≠ T := fun he => by
    have hs := (mem_powersetCard.mp hS).2
    have ht := (mem_powersetCard.mp hT).2
    rw [he,ht] at hs
    omega
  simp_rw [mul_sum, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_eq_zero fun _ _ => minor_ortho d hst _ _

end
end SpectralEdge.RandomCharpoly
