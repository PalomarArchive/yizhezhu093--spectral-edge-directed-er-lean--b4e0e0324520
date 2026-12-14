module

public import Star
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
## Logarithmic contraction for a regularized star

The positive offset η is the extra coordinate in the log-sum estimate.
It never changes between the two configurations. The edge update is
nonexpansive, so each level retains the full contraction from this offset.
-/

@[expose] public section

namespace SpectralEdge.Star
open Real Filter Topology Finset
noncomputable section

variable {n : ℕ} {η D t K U' V' r U V : ℝ} {x y : ℕ → ℝ}

/-- A scalar form of the log-sum inequality, before summing over children. -/
private lemma log_share {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : 0 < X) (hY : 0 < Y) (h : log a - log b ≤ t) :
    a * (log X - log Y) ≤ t*a + (X/Y*b-a) := by
  have hp := log_le_sub_one_of_pos (div_pos (mul_pos (div_pos hX hY) hb) ha)
  rw [log_div (mul_pos (div_pos hX hY) hb).ne' ha.ne', log_mul (div_pos hX hY).ne'
    hb.ne', log_div hX.ne' hY.ne'] at hp
  have hm := mul_le_mul_of_nonneg_right hp ha.le
  rw [sub_mul _ 1 a, div_mul_cancel₀ _ ha.ne'] at hm
  linarith only [hm, mul_le_mul_of_nonneg_right h ha.le]

private lemma sum_contract_one (he : 0 < η) (ht : 0 ≤ t) (hn : (n : ℝ) ≤ D)
    (hx : ∀ i < n, 0 < x i ∧ x i ≤ 1/η)
    (hy : ∀ i < n, 0 < y i ∧ y i ≤ 1/η)
    (h : ∀ i < n, log (x i) - log (y i) ≤ t) :
    log (η + ∑ i ∈ range n, x i) - log (η + ∑ i ∈ range n, y i) ≤
      D/(η^2+D)*t := by
  let X := η + ∑ i ∈ range n, x i
  let Y := η + ∑ i ∈ range n, y i
  have hX : 0 < X := add_pos_of_pos_of_nonneg he
    (sum_nonneg fun i hi => (hx i (mem_range.mp hi)).1.le)
  have hY : 0 < Y := add_pos_of_pos_of_nonneg he
    (sum_nonneg fun i hi => (hy i (mem_range.mp hi)).1.le)
  have hD : 0 ≤ D := (Nat.cast_nonneg n).trans hn
  have hd : 0 < η^2 + D := by positivity
  have h₁ := Finset.sum_le_sum (s := range n) fun i hi =>
    log_share (hx i (mem_range.mp hi)).1 (hy i (mem_range.mp hi)).1 hX hY
      (h i (mem_range.mp hi))
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum] at h₁
  have h₀ := log_share he he hX hY (t := 0) (sub_self _).le
  have hid : X/Y * (η + ∑ i ∈ range n, y i) = η + ∑ i ∈ range n, x i :=
    div_mul_cancel₀ X hY.ne'
  have hlog : X * (log X - log Y) ≤ t * (∑ i ∈ range n, x i) := by
    rw [show X = η + ∑ i ∈ range n, x i from rfl] at *
    linarith only [h₁, h₀, hid]
  have hxsum : (∑ i ∈ range n, x i) ≤ D / η := by
    have hb := sum_le_card_nsmul (range n) x (1/η) (fun i hi => (hx i (mem_range.mp hi)).2)
    rw [card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hb
    exact hb.trans (div_le_div_of_nonneg_right hn he.le)
  have heff : (∑ i ∈ range n, x i) ≤ X * (D/(η^2+D)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd]
    unfold X
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ he).mp hxsum) he.le]
  apply le_of_mul_le_mul_left _ hX
  exact hlog.trans ((mul_le_mul_of_nonneg_left heff ht).trans_eq (by ring))

/-- The local degree bound D can be any real upper bound on the number
of children, including a bound common to a whole generation. -/
theorem sum_contract (he : 0 < η) (ht : 0 ≤ t) (hn : (n : ℝ) ≤ D)
    (hx : ∀ i < n, 0 < x i ∧ x i ≤ 1/η)
    (hy : ∀ i < n, 0 < y i ∧ y i ≤ 1/η)
    (h : ∀ i < n, |log (x i) - log (y i)| ≤ t) :
    |log (η + ∑ i ∈ range n, x i) - log (η + ∑ i ∈ range n, y i)| ≤
      D/(η^2+D)*t := by
  refine abs_sub_le_iff.mpr ⟨sum_contract_one he ht hn hx hy ?_,
    sum_contract_one he ht hn hy hx ?_⟩
  · exact fun i hi => (abs_sub_le_iff.mp (h i hi)).1
  · exact fun i hi => (abs_sub_le_iff.mp (h i hi)).2

private lemma log_add_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h₁ : log a - log b ≤ t) (h₂ : log c - log d ≤ t) :
    log (a+c) - log (b+d) ≤ t := by
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_log ha, Real.exp_add, Real.exp_log hb] at h₁
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_log hc, Real.exp_add, Real.exp_log hd] at h₂
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_log (add_pos ha hc), Real.exp_add,
    Real.exp_log (add_pos hb hd), mul_add]
  exact add_le_add h₁ h₂

private lemma msg_log (hV : 0 < V) :
    log (msg r U V) = -log (U + r^2/V) := by
  have he : (msg r U V)⁻¹ = U + r^2/V := by
    rw [msg, inv_div, add_div, mul_div_cancel_right₀ _ hV.ne', add_comm]
  rw [← he, log_inv, neg_neg]

/-- Since 1/X = U + r²/V, the edge update need not lose a factor of two. -/
theorem msg_contract (hr : 0 < r) (hU : 0 < U) (hV : 0 < V)
    (hU' : 0 < U') (hV' : 0 < V')
    (hu : |log U - log U'| ≤ t) (hv : |log V - log V'| ≤ t) :
    |log (msg r U V) - log (msg r U' V')| ≤ t := by
  rw [msg_log hV, msg_log hV', neg_sub_neg]
  have h₁ := div_pos (sq_pos_of_pos hr) hV
  have h₂ := div_pos (sq_pos_of_pos hr) hV'
  refine abs_sub_le_iff.mpr ⟨log_add_le hU' hU h₂ h₁ (abs_sub_le_iff.mp hu).2 ?_,
    log_add_le hU hU' h₁ h₂ (abs_sub_le_iff.mp hu).1 ?_⟩
  · rw [log_div (sq_pos_of_pos hr).ne' hV'.ne', log_div (sq_pos_of_pos hr).ne' hV.ne']
    linarith only [(abs_sub_le_iff.mp hv).1]
  · rw [log_div (sq_pos_of_pos hr).ne' hV.ne', log_div (sq_pos_of_pos hr).ne' hV'.ne']
    linarith only [(abs_sub_le_iff.mp hv).2]

def factor (η K : ℝ) (k : ℕ) := K*((k:ℝ)+1) / (η^2 + K*((k:ℝ)+1))

theorem factor_pos (he : 0 < η) (hK : 0 < K) (k : ℕ) : 0 < factor η K k := by
  unfold factor
  positivity

/-- Bound an individual contraction by the exponential of a telescoping
logarithmic difference. We use log((x+1)/x) ≤ 1/x at x = k+1. -/
private lemma factor_step (he : 0 < η) (hK : 0 < K) (k : ℕ) :
    factor η K k ≤ exp (-(η^2/(η^2+K)) *
      (log ((k:ℝ)+1+1) - log ((k:ℝ)+1))) := by
  let x := (k:ℝ) + 1
  let c := η^2/(η^2+K)
  have hx : 0 < x := by unfold x; positivity
  have hx' : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hc : 0 < c := by unfold c; positivity
  have hlog : log (x+1) - log x ≤ 1/x := by
    rw [← log_div (by positivity) hx.ne']
    apply (log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)).trans
    rw [add_div, div_self hx.ne']
    linarith
  have hdiv : c*(1/x) ≤ η^2/(η^2+K*x) := by
    unfold c
    rw [mul_one_div, div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg η)]
  have hsum : η^2/(η^2+K*x) + factor η K k = 1 := by
    change η^2/(η^2+K*x) + K*x/(η^2+K*x) = 1
    rw [← add_div, div_self (by positivity)]
  change factor η K k ≤ exp (-c * (log (x+1) - log x))
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hdiv, hsum, mul_le_mul_of_nonneg_left hlog hc.le]

/-- A linear degree envelope suffices for polynomial decay. -/
theorem factor_product (he : 0 < η) (hK : 0 < K) (n : ℕ) :
    (∏ k ∈ range n, factor η K k) ≤ ((n:ℝ)+1)^(-(η^2/(η^2+K))) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_succ]
    apply (mul_le_mul ih (factor_step he hK n) (factor_pos he hK n).le
      (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

/-- Even a logarithmically growing terminal discrepancy disappears under
the product of generation-wise contraction factors. -/
theorem factor_limit (he : 0 < η) (hK : 0 < K) (C : ℝ) :
    Tendsto (fun n : ℕ => (∏ k ∈ range n, factor η K k) *
      (C+log ((n:ℝ)+1))) atTop (𝓝 0) := by
  let c := η^2/(η^2+K)
  have hc : 0 < c := by unfold c; positivity
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-c) *
      (C + log ((n:ℝ)+1))) atTop (𝓝 0) := by
    have h₁ := ((tendsto_rpow_neg_atTop hc).comp hx).mul_const C
    have h₂ := (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp hx
    have h := h₁.add h₂
    rw [zero_mul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, mul_add, div_eq_mul_inv, Real.rpow_neg (by positivity :
      0 ≤ (n:ℝ)+1)]
    ring
  have hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ C + log ((n:ℝ)+1) := by
    filter_upwards [(Real.tendsto_log_atTop.comp hx).eventually_ge_atTop (-C)] with n hn
    change -C ≤ log ((n:ℝ)+1) at hn
    linarith only [hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hpos] with n hn
    exact mul_nonneg (prod_nonneg fun i _ => (factor_pos he hK i).le) hn
  · filter_upwards [hpos] with n hn
    exact mul_le_mul_of_nonneg_right (factor_product he hK n) hn

end
end SpectralEdge.Star
