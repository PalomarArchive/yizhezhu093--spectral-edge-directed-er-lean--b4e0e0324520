module

public import TraceIdentity

/-! # Mean trace and the contribution of shorter periods -/

@[expose] public section

namespace SpectralEdge.TraceLimit
open Bernoulli MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

variable {n k : ℕ} [NeZero k] {d : ℝ}

theorem root_le (hd : 1 < d) : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd.le

private theorem fibers (hd : 1 < d) (hn : 0 < n) (hn' : d ≤ n) (m : ℕ) :
    (∑ w ∈ (family k n).filter (fun w => (vs w).card = m), weight d (step k) w) ≤
      if m = k then d^k else (Real.sqrt d)^k := by
  let S := (family k n).filter fun w => (vs w).card = m
  have hpos := zero_lt_one.trans hd
  have hw (w : Fin k → Fin n) (hw : w ∈ S) : weight d (step k) w ≤ prob d n ^ m := by
    exact pow_le_pow_of_le_one (prob_nonneg _ _) (prob_le _ _)
      ((mem_filter.mp hw).2.ge.trans (vertices_le _ _))
  have h : (∑ w ∈ S, weight d (step k) w) ≤ d^m := by
    refine (sum_le_card_nsmul S _ _ hw).trans ?_
    rw [nsmul_eq_mul]
    have hc : (S.card : ℝ) ≤ (n:ℝ)^m := by exact_mod_cast family_bound n m k
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (prob_nonneg _ _) _)).trans_eq ?_
    rw [prob_eq hpos.le hn' hn, ← mul_pow, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  by_cases hmk : m = k
  · rw [if_pos hmk]
    exact h.trans_eq (congrArg (fun r : ℕ => d^r) hmk)
  rw [if_neg hmk]
  by_cases he : S.Nonempty
  · obtain ⟨w,hw'⟩ := he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw'
    have hl := (family_divisor h₁).resolve_left (fun e => hmk (h₂.symm.trans e))
    rw [h₂] at hl
    refine h.trans ?_
    have ha := pow_le_pow_right₀ (root_le hd) hl
    rw [pow_mul, Real.sq_sqrt hpos.le] at ha
    exact ha
  · change (∑ w ∈ S, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    positivity

private theorem functional_bound (hd : 1 < d) (hn : 0 < n) (hn' : d ≤ n) :
    (∑ w ∈ family k n, weight d (step k) w) ≤ d^k + k * (Real.sqrt d)^k := by
  have hi : ∀ w ∈ family k n, (vs w).card ∈ range (k+1) := by
    intro w _
    have h := rank_le w
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  rw [← sum_fiberwise_of_maps_to hi]
  refine (sum_le_sum (fun m _ => fibers (k := k) hd hn hn' m)).trans ?_
  rw [sum_range_succ,if_pos rfl]
  have h : (∑ m ∈ range k, if m = k then d^k else (Real.sqrt d)^k) =
      (∑ _m ∈ range k, (Real.sqrt d)^k) :=
    sum_congr rfl fun _ hm => if_neg (mem_range.mp hm).ne
  rw [h,sum_const,card_range,nsmul_eq_mul,add_comm]

theorem mean_bound (hd : 1 < d) (k : ℕ) [NeZero k] :
    ∀ᶠ n : ℕ in atTop, d^k ≤ (∫ ω, walks k ω ∂law d n) ∧
      (∫ ω, walks k ω ∂law d n) ≤ d^k + k * (Real.sqrt d)^k + 1 := by
  have hpos := zero_lt_one.trans hd
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop d),
    bad_bound hpos.le (step k)] with n hn hn' hb
  rw [first_moment]
  constructor
  · have h : d^k = ∑ _w : Fin k → Fin n, prob d n ^ k := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,prob_eq hpos.le hn' hn, ← mul_pow,
        mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    rw [h]
    apply sum_le_sum
    intro w _
    apply pow_le_pow_of_le_one (prob_nonneg _ _) (prob_le _ _)
    exact card_image_le.trans (by simp)
  · refine le_trans ?_ (add_le_add (functional_bound (k := k) hd hn hn') hb)
    rw [family,sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    by_cases h : Functional (step k) w <;> simp [h,bad]

end
end SpectralEdge.TraceLimit
