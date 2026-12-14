module

public import BinomialRatio

@[expose] public section

noncomputable section
namespace SpectralEdge.SmallBall
open Finset
variable {n k : ℕ} {q t : ℝ}

theorem total (n : ℕ) (q : ℝ) :
    ∑ i ∈ range (n+1), term n q i = 1 := by
  have h := add_pow q (1-q) n
  rw [show q+(1-q)=1 by ring, one_pow] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i _
  unfold term
  ring

theorem half_bound (hq : 0 < q) (hq' : q < 1)
    (ht : 1 ≤ t) (ht' : t^2 ≤ 2*(n:ℝ)*q*(1-q)) (hk : (k:ℝ) ≤ n*q) :
    term n q k ≤ 10 / t := by
  have ht₀ : 0 < t := by linarith
  have hq₀ := sub_pos.mpr hq'
  have hp : 0 ≤ 1-1/t := sub_nonneg.mpr
    ((one_div_le_one_div_of_le one_pos ht).trans_eq one_div_one)
  have he := one_div_pos.mpr ht₀
  have hlower (j : ℕ) (hj : (j:ℝ) ≤ t/4) :
      term n q k * (1-j*(1/t)) ≤ term n q (k+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ] at hj ⊢
      refine le_trans ?_ (step hq hq' ht ht' hk hj)
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by linarith)) hp)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (nonneg n k hq hq')
      nlinarith [mul_nonneg (Nat.cast_nonneg j (α := ℝ)) (sq_nonneg (1/t))]

  let m := ⌊t/4⌋₊
  have hm : (m:ℝ) ≤ t/4 := Nat.floor_le (by positivity)
  have hm' : t/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hbig : t/4 ≤ n*(1-q) := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg (1-q))]
  have hsub : (range (m+1)).image (fun j => k+j) ⊆ range (n+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h : (i:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact_mod_cast (show (k:ℝ)+i ≤ n by linarith)
  have hsum : ∑ j ∈ range (m+1), term n q (k+j) ≤ 1 := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := term n q) hsub
      (fun i _ _ => nonneg n i hq hq')
    rw [sum_image (fun _ _ _ _ heq => Nat.add_left_cancel heq),total] at hh
    exact hh
  have hl : ∑ _j ∈ range (m+1), term n q k * (1/2) ≤ 1 := by
    refine (sum_le_sum ?_).trans hsum
    intro j hj
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    apply le_trans _ (hlower j (hj'.trans hm))
    apply mul_le_mul_of_nonneg_left _ (nonneg n k hq hq')
    rw [← div_eq_mul_one_div]
    have : (j:ℝ)/t ≤ 1/4 := (div_le_iff₀ ht₀).mpr (by linarith)
    linarith
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hl
  rw [le_div_iff₀ ht₀]
  nlinarith [mul_le_mul_of_nonneg_right hm'.le (nonneg n k hq hq')]

theorem binomial (n k : ℕ) {p : ℝ} (h : 0 < p) (hp : p ≤ 1/2) (hn : 0 < n) :
    (n.choose k : ℝ) * p^k * (1-p)^(n-k) ≤ 10 / Real.sqrt (n*p) := by
  have h₁ : p < 1 := by linarith
  have ht : 0 < Real.sqrt (n*p) := by positivity
  by_cases hk : n < k
  · rw [Nat.choose_eq_zero_of_lt hk,Nat.cast_zero, zero_mul, zero_mul]
    positivity
  have hk' := not_lt.mp hk
  change term n p k ≤ _
  by_cases hh : Real.sqrt (n*p) < 1
  · have hb := single_le_sum (f := term n p) (fun i _ => nonneg n i h h₁)
      (mem_range.mpr (Nat.lt_succ_of_le hk'))
    rw [total] at hb
    exact hb.trans ((le_div_iff₀ ht).mpr (by linarith))
  have hu : (Real.sqrt (n*p))^2 ≤ 2*(n:ℝ)*p*(1-p) := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ n*p by positivity)]
  rcases le_total (k:ℝ) (n*p) with h₀|h₀
  · exact half_bound h h₁ (not_lt.mp hh) hu h₀
  have hl : ((n-k:ℕ):ℝ) ≤ n*(1-p) := by rw [Nat.cast_sub hk']; linarith
  have he : (Real.sqrt (n*p))^2 ≤ 2*(n:ℝ)*(1-p)*(1-(1-p)) :=
    hu.trans_eq (by ring)
  have ha := half_bound (sub_pos.mpr h₁) (by linarith) (not_lt.mp hh) he hl
  have hb : term n (1-p) (n-k) = term n p k := by
    rw [term,term,Nat.choose_symm hk',Nat.sub_sub_self hk',sub_sub_cancel]
    ring
  rwa [hb] at ha

end SpectralEdge.SmallBall
end
