module

public import Bernoulli

/-!
## Probabilities of fixed directed patterns

The law includes loops and both orientations as independent coordinates.
A rooted pattern with k vertices uses k−1 nonroot labels. We distinguish
a sum over labelings from a probability of a union: the latter identity
requires the events for distinct labelings to be disjoint.
-/

@[expose] public section

namespace SpectralEdge.Pattern
open Bernoulli MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

variable {n : ℕ} {d : ℝ}

def constraints (A B : Finset (Fin n × Fin n)) : Set (Ω n) :=
  {ω | (∀ e ∈ A, ω e = true) ∧ (∀ e ∈ B, ω e = false)}

theorem probability (d : ℝ) {A B : Finset (Fin n × Fin n)} (hAB : Disjoint A B) :
    (law d n).real (constraints A B) =
      (prob d n)^A.card * (1 - prob d n)^B.card := by
  let E (e : Fin n × Fin n) := if e ∈ A then ({true} : Set Bool) else {false}
  have hv : constraints A B =
      ⋂ e ∈ A ∪ B, (fun ω : Ω n => ω e) ⁻¹' E e := by
    ext ω
    simp only [constraints, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨ha, hb⟩ e he
      rcases Finset.mem_union.mp he with h | h
      · simpa [E, h] using ha e h
      · simpa [E, Finset.disjoint_right.mp hAB h] using hb e h
    · intro h
      constructor
      · exact fun e he => by simpa [E,he] using h e (Finset.mem_union_left B he)
      · exact fun e he => by
          simpa [E, Finset.disjoint_right.mp hAB he] using h e (Finset.mem_union_right A he)
  have hm (e) : MeasurableSet (E e) := .of_discrete
  have hg (e) : law d n ((fun ω : Ω n => ω e) ⁻¹' E e) = bit d n (E e) := by
    rw [← Measure.map_apply (measurable_pi_apply e) (hm e), marginal]
  have ha : (∏ e ∈ A, bit d n (E e)) = (bit d n {true})^A.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun e he => by simp [E,he])
  have hb : (∏ e ∈ B, bit d n (E e)) = (bit d n {false})^B.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun e he => by simp [E,Finset.disjoint_right.mp hAB he])
  rw [measureReal_def, hv, (independent_bits d n).measure_inter_preimage_eq_mul
    (A ∪ B) (sets := E) (fun e _ => hm e)]
  simp only [hg, Finset.prod_union hAB, ha, hb, bit_true, bit_false, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (prob_nonneg d n),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_le d n))]

/-- The number of injections of k−1 labeled vertices avoiding the root. -/
abbrev Labels (i : Fin n) (k : ℕ) := Fin (k-1) ↪ {j : Fin n // j ≠ i}

theorem label_count (i : Fin n) (k : ℕ) :
    Fintype.card (Labels i k) = (n-1).descFactorial (k-1) := by
  unfold Labels
  have he : Fintype.card {j : Fin n // j ≠ i} = n-1 := by
    simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun j : Fin n => j = i)
  rw [Fintype.card_embedding_eq, Fintype.card_fin, he]

/-- Every new distinct label contributes a factor
(n−1−j)d/n, whose limit is d for fixed j. -/
theorem present_limit (d : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n-1).descFactorial k : ℝ) * (d/n)^k) atTop (𝓝 (d^k)) := by
  induction k with
  | zero => simp [Nat.descFactorial]
  | succ k ih =>
    have hr : Tendsto (fun n : ℕ => ((k+1 : ℕ) : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := ih.mul ((hr.const_sub 1).mul_const d)
    rw [sub_zero, one_mul, ← pow_succ] at he
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub,
      Nat.cast_sub (show 1 + k ≤ n by omega), Nat.add_comm 1 k, pow_succ]
    field_simp

/-- A fixed correction to the number of tested absences does not affect
the exponential limit. The zero-slope case uses natural subtraction. -/
theorem absent_limit (d : ℝ) (b c : ℕ) :
    Tendsto (fun n : ℕ => (1 - d/n)^(b*n - c)) atTop (𝓝 (Real.exp (-d*b))) := by
  by_cases hb : b = 0
  · simp [hb]
  have hz : Tendsto (fun n : ℕ => d/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := hz.const_sub 1
  rw [sub_zero] at ht
  have hr : Tendsto (fun n : ℕ => (1 - d/n)^n) atTop (𝓝 (Real.exp (-d))) := by
    simpa only [neg_div, sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-d)
  have h := (hr.pow b).div (ht.pow c) (by simp)
  rw [one_pow, div_one, ← Real.exp_nat_mul, mul_comm (b:ℝ)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop c, ht.eventually_const_lt zero_lt_one] with n hn hp
  have hcn : c ≤ b*n := hn.trans (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hb))
  rw [pow_sub₀ _ hp.ne' hcn, Nat.mul_comm b n, pow_mul]
  exact div_eq_mul_inv _ _

/-- Total weight of all injective labelings of one fixed rooted pattern,
before any division by symmetries of that pattern. -/
theorem factor_limit (_hd : 0 ≤ d) (k m c : ℕ) :
    Tendsto (fun n : ℕ => ((n-1).descFactorial (k-1) : ℝ) *
      (d/n)^(k-1) * (1-d/n)^(2*m*n-c)) atTop
        (𝓝 (d^(k-1) * Real.exp (-2*d*m))) := by
  have h := (present_limit d (k-1)).mul (absent_limit d (2*m) c)
  rw [show -d*((↑(2*m : ℕ)) : ℝ) = -2*d*m by push_cast; ring] at h
  exact h

theorem clipped_factor_limit (hd : 0 ≤ d) (k m c : ℕ) :
    Tendsto (fun n : ℕ => ((n-1).descFactorial (k-1) : ℝ) *
      (prob d n)^(k-1) * (1-prob d n)^(2*m*n-c)) atTop
        (𝓝 (d^(k-1) * Real.exp (-2*d*m))) := by
  refine (factor_limit hd k m c).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d),
    eventually_gt_atTop (0 : ℕ)] with n hdn hn
  rw [prob_eq hd hdn hn]

end
end SpectralEdge.Pattern
