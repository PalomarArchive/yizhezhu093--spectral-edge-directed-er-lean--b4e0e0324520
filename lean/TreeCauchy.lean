module

public import TreeDefs

/-!
## Deterministic convergence of the finite-depth messages

The discrepancies are measured after taking logarithms. At a fixed
truncation depth n their maximum is O(1 + log(n+1)); multiplication
by the contraction factors from all preceding levels makes this vanish.
-/

@[expose] public section

namespace SpectralEdge.TreeSpace
open Real Finset Star Filter Topology
noncomputable section

variable {r η K : ℝ} {k : ℕ} {ω : Ω}

theorem branchSum_meas {f : Ω → ℝ} (hf : Measurable f) (η : ℝ) (b : Bool) :
    Measurable (branchSum η f b) := by
  have hm : Measurable (fun z : Ω × ℕ => η + ∑ i ∈ range z.2, f (branch (b,i) z.1)) :=
    measurable_from_prod_countable_left fun k => measurable_const.add
      ((range k).measurable_sum (f := fun i ω => f (branch (b,i) ω))
        (fun i _ => hf.comp (branch_meas (b,i))))
  exact hm.comp (measurable_id.prodMk (count_meas b))

theorem iter_meas (r η : ℝ) (n : ℕ) : Measurable (iter r η n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hu := branchSum_meas ih η false
    have hv := branchSum_meas ih η true
    exact hv.div (measurable_const.add (hu.mul hv))

theorem branchSum_lower {f : Ω → ℝ} (hf : ∀ ω, 0 < f ω)
    (η : ℝ) (b : Bool) (ω : Ω) : η ≤ branchSum η f b ω :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => (hf _).le)

theorem iter_bounds (hr : 0 < r) (he : 0 < η) (n : ℕ) (ω : Ω) :
    0 < iter r η n ω ∧ iter r η n ω ≤ 1/η := by
  induction n generalizing ω with
  | zero => exact ⟨div_pos one_pos he, le_rfl⟩
  | succ n ih =>
    have hu := branchSum_lower (fun w => (ih w).1) η false ω
    have hv := branchSum_lower (fun w => (ih w).1) η true ω
    have hp := msg_pos hr (he.trans_le hu) (he.trans_le hv)
    rw [iter]
    exact ⟨hp, (le_div_iff₀ he).mpr ((mul_le_mul_of_nonneg_left hu hp.le).trans
      (msg_lt hr (he.trans_le hu) (he.trans_le hv)).le)⟩

/-- A linear envelope for the reciprocal at a vertex with a prescribed
degree bound. Only the outgoing degree is needed here. -/
private lemma inv_bound (hr : 0 < r) (he : 0 < η) (hK : 0 < K)
    (h : GoodAt K k 0 ω) (m : ℕ) :
    (iter r η m ω)⁻¹ ≤ (η + K/η + r^2/η) * ((k:ℝ)+1) := by
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  cases m with
  | zero =>
    rw [iter, inv_div, div_one]
    exact (le_add_of_nonneg_right (div_pos hK he).le).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ r^2/η)).trans
        (le_mul_of_one_le_right (by positivity) hk))
  | succ m =>
    let U := branchSum η (iter r η m) false ω
    let V := branchSum η (iter r η m) true ω
    have hv : η ≤ V := branchSum_lower (fun w => (iter_bounds hr he m w).1) η true ω
    have hsum : U ≤ η + K*((k:ℝ)+1)/η := by
      apply add_le_add le_rfl
      have hb := sum_le_card_nsmul (range (count false ω))
        (fun i => iter r η m (branch (false,i) ω)) (1/η)
        (fun i _ => (iter_bounds hr he m _).2)
      rw [card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hb
      exact hb.trans (div_le_div_of_nonneg_right (h false) he.le)
    change (msg r U V)⁻¹ ≤ _
    rw [msg, inv_div, add_div, mul_div_cancel_right₀ _ (he.trans_le hv).ne']
    have hp := div_le_div_of_nonneg_left (sq_nonneg r) he hv
    rw [mul_div_right_comm] at hsum
    linarith only [hsum, hp, le_mul_of_one_le_right he.le hk,
      le_mul_of_one_le_right (div_nonneg (sq_nonneg r) he.le) hk]

private def envelope (r η K : ℝ) := (η + K/η + r^2/η) / η

private lemma envelope_one (hr : 0 < r) (he : 0 < η) (hK : 0 < K) :
    1 ≤ envelope r η K :=
  (one_le_div he).mpr ((le_add_of_nonneg_right (div_pos hK he).le).trans
    (le_add_of_nonneg_right (by positivity)))

private lemma terminal_bound (hr : 0 < r) (he : 0 < η) (hK : 0 < K)
    (h : GoodAt K k 0 ω) (m l : ℕ) :
    |log (iter r η m ω) - log (iter r η l ω)| ≤
      log (envelope r η K) + log ((k:ℝ)+1) := by
  have hp := one_pos.trans_le (envelope_one hr he hK)
  have h₁ (m l : ℕ) : log (iter r η m ω) - log (iter r η l ω) ≤
      log (envelope r η K) + log ((k:ℝ)+1) := by
    obtain ⟨hm, hm'⟩ := iter_bounds hr he m ω
    have hl := (iter_bounds hr he l ω).1
    rw [← log_div hm.ne' hl.ne', ← log_mul hp.ne' (by positivity)]
    apply log_le_log (div_pos hm hl)
    rw [div_eq_mul_inv]
    refine (mul_le_mul hm' (inv_bound hr he hK h l) (inv_pos.mpr hl).le
      (div_pos one_pos he).le).trans_eq ?_
    unfold envelope
    ring
  exact abs_sub_le_iff.mpr ⟨h₁ m l, h₁ l m⟩

private def partialProd (η K : ℝ) (k : ℕ) := ∏ i ∈ range k, factor η K i
private def error (r η K : ℝ) (k : ℕ) :=
  partialProd η K k * (log (envelope r η K) + log ((k:ℝ)+1))

private lemma partialProd_pos (he : 0 < η) (hK : 0 < K) (k : ℕ) :
    0 < partialProd η K k := prod_pos fun i _ => factor_pos he hK i

private lemma error_nonneg (hr : 0 < r) (he : 0 < η) (hK : 0 < K) (k : ℕ) :
    0 ≤ error r η K k :=
  mul_nonneg (partialProd_pos he hK k).le (add_nonneg (log_nonneg (envelope_one hr he hK))
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))))

/-- Prefix weights keep the cut level k+n fixed when passing to a child.
At depth k+n the two remaining iteration counts can be arbitrary. -/
private theorem weighted (hr : 0 < r) (he : 0 < η) (hK : 0 < K)
    (h : ∀ n, GoodAt K k n ω) {m l n : ℕ} (hm : n ≤ m) (hl : n ≤ l) :
    partialProd η K k * |log (iter r η m ω) - log (iter r η l ω)| ≤ error r η K (k+n) := by
  induction n generalizing k ω m l with
  | zero =>
    exact mul_le_mul_of_nonneg_left (terminal_bound hr he hK (h 0) m l)
      (partialProd_pos he hK k).le
  | succ n ih =>
    obtain _ | m := m
    · omega
    obtain _ | l := l
    · omega
    let t := error r η K (k+(n+1)) / partialProd η K (k+1)
    have ht : 0 ≤ t := div_nonneg (error_nonneg hr he hK _) (partialProd_pos he hK _).le
    have hchild (b : Bool) (i : ℕ) (hi : i < count b ω) :
        |log (iter r η m (branch (b,i) ω)) - log (iter r η l (branch (b,i) ω))| ≤ t := by
      apply (le_div_iff₀ (partialProd_pos he hK _)).mpr
      rw [mul_comm, show k+(n+1) = k+1+n by omega]
      exact ih (ω := branch (b,i) ω) (k := k+1) (fun j => h (j+1) b i hi)
        (Nat.le_of_succ_le_succ hm) (Nat.le_of_succ_le_succ hl)
    have hsum (b : Bool) :
        |log (branchSum η (iter r η m) b ω) - log (branchSum η (iter r η l) b ω)| ≤
          factor η K k * t :=
      sum_contract (x := fun i => iter r η m (branch (b,i) ω))
        (y := fun i => iter r η l (branch (b,i) ω)) he ht (h 0 b)
        (fun _ _ => iter_bounds hr he m _) (fun _ _ => iter_bounds hr he l _) (hchild b)
    have hp (j : ℕ) (b : Bool) :=
      he.trans_le (branchSum_lower (fun w => (iter_bounds hr he j w).1) η b ω)
    have hstep := msg_contract hr (hp m false) (hp m true) (hp l false) (hp l true)
      (hsum false) (hsum true)
    rw [iter, iter]
    refine (mul_le_mul_of_nonneg_left hstep (partialProd_pos he hK k).le).trans_eq ?_
    have hnext : partialProd η K (k+1) = partialProd η K k * factor η K k :=
      prod_range_succ _ _
    rw [← mul_assoc, ← hnext]
    exact mul_div_cancel₀ _ (partialProd_pos he hK _).ne'

/-- Two arbitrary deeper truncations have vanishing log discrepancy. -/
theorem iter_cauchy (hr : 0 < r) (he : 0 < η) (hK : 0 < K) (h : Good K ω) :
    CauchySeq (fun n => log (iter r η n ω)) := by
  have hlim : Tendsto (error r η K) atTop (𝓝 0) := factor_limit he hK (log (envelope r η K))
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨n, fun m hm l hl => ?_⟩
  have hb := weighted hr he hK h hm hl
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hn
  simpa only [partialProd, range_zero, prod_empty, one_mul, zero_add] using hb

end
end SpectralEdge.TreeSpace
