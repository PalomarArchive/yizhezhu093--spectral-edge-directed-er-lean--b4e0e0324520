module

public import TreeDefs
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
## Almost-sure control of count growth down the tree

At each step a union bound over the children costs a factor 2d.
The Poisson tail at depth n decays exponentially fast in K(n+1).
Taking K sufficiently large makes the resulting series summable.
-/

@[expose] public section

namespace SpectralEdge.TreeSpace
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section

variable {d K : ℝ}

private def bad (K : ℝ) (k n : ℕ) : Set Ω := {ω | ¬ GoodAt K k n ω}

private def step (b : Bool) (E : Set Ω) : Set Ω :=
  ⋃ m : ℕ, ⋃ i ∈ Finset.range m, {ω | count b ω = m} ∩ branch (b,i) ⁻¹' E

private def large (b : Bool) (t : ℝ) : Set Ω := {ω | t < (count b ω : ℝ)}

private theorem bad_zero (K : ℝ) (k : ℕ) :
    bad K k 0 = large false (K*(k+1)) ∪ large true (K*(k+1)) := by
  ext ω
  simp [bad, GoodAt, large, not_and_or]
  rw [imp_iff_not_or, not_le]

private theorem bad_succ (K : ℝ) (k n : ℕ) :
    bad K k (n+1) = step false (bad K (k+1) n) ∪ step true (bad K (k+1) n) := by
  ext ω
  simp [bad, GoodAt, step, not_and_or]
  rw [imp_iff_not_or]
  simp

private theorem step_meas (b : Bool) {E : Set Ω} (hE : MeasurableSet E) :
    MeasurableSet (step b E) :=
  MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    ((count_meas b) (measurableSet_singleton m)).inter ((branch_meas (b,i)) hE)

private theorem bad_meas (K : ℝ) (k n : ℕ) : MeasurableSet (bad K k n) := by
  induction n generalizing k with
  | zero =>
    rw [bad_zero]
    have hm : Measurable (fun j : ℕ => (j : ℝ)) := .of_discrete
    exact (measurableSet_lt measurable_const (hm.comp (count_meas false))).union
      (measurableSet_lt measurable_const (hm.comp (count_meas true)))
  | succ n ih =>
    rw [bad_succ]
    exact (step_meas _ (ih _)).union (step_meas _ (ih _))

private theorem weighted_count (hd : 0 ≤ d) (b : Bool) :
    (∑' m : ℕ, (m : ℝ≥0∞) * law d {ω | count b ω = m}) = ENNReal.ofReal d := by
  have hi := count_integrable hd b
  have he := count_mean hd b
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    hi.aestronglyMeasurable] at he
  have he' := congrArg ENNReal.ofReal he
  have hm : Measurable (fun n : ℕ => ENNReal.ofReal (n : ℝ)) := .of_discrete
  rw [ENNReal.ofReal_toReal hi.lintegral_lt_top.ne, ← lintegral_map hm (count_meas b),
    lintegral_countable'] at he'
  refine Eq.trans (tsum_congr fun m => ?_) he'
  rw [Measure.map_apply (count_meas b) (measurableSet_singleton m), ENNReal.ofReal_natCast]
  rfl

/-- A child subtree is independent of the count determining whether it
is present. Summing over the choices of that child gives E[N] = d. -/
private theorem step_bound (hd : 0 ≤ d) (b : Bool) {E : Set Ω} (hE : MeasurableSet E) :
    (law d).real (step b E) ≤ d * (law d).real E := by
  have he (m i : ℕ) : law d ({ω | count b ω = m} ∩ branch (b,i) ⁻¹' E) =
      law d {ω | count b ω = m} * law d E := by
    have he := (count_branch_indep d b (b,i)).measure_inter_preimage_eq_mul
      {m} E (measurableSet_singleton _) hE
    rw [← Measure.map_apply (branch_meas (b,i)) hE, branch_map] at he
    exact he
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hd measureReal_nonneg)
  rw [ENNReal.ofReal_mul hd, ofReal_measureReal, ← weighted_count hd b, ← ENNReal.tsum_mul_right]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun m => ?_)
  refine (measure_biUnion_finset_le (Finset.range m) _).trans ?_
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc, le_refl]

/-- Exponential Markov bound obtained directly from the Poisson mass
function. The factor exp(-d) is at most one. -/
private theorem count_tail (hd : 0 ≤ d) (b : Bool) (t : ℝ) :
    (law d).real (large b t) ≤ Real.exp (-t) * Real.exp (d * Real.exp 1) := by
  let E (n : ℕ) := {ω | count b ω = n ∧ t < n}
  have hu : large b t ⊆ ⋃ n, E n := fun ω h =>
    Set.mem_iUnion.mpr ⟨count b ω, rfl, h⟩
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d * Real.exp 1)).mul_left
    (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ] at hs
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  by_cases ht : t < (n : ℝ)
  · have he : E n = {ω | count b ω = n} := by ext; simp [E, ht]
    rw [he, ← ofReal_measureReal, count_law hd]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm (d^n), ← mul_assoc,
      ← Real.exp_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
      (by positivity)
  · have he : E n = ∅ := by ext; simp [E, ht]
    rw [he, measure_empty]
    exact bot_le

/-- The geometric factor includes the cost of choosing one child at
each of n generations and the tail penalty for the extra depth. -/
private theorem generation_bound (hd : 0 ≤ d) (K : ℝ) (k n : ℕ) :
    (law d).real (bad K k n) ≤
      (2*d*Real.exp (-K)) ^ n * Real.exp (-K) ^ (k+1) * (2*Real.exp (d * Real.exp 1)) := by
  induction n generalizing k with
  | zero =>
    rw [bad_zero]
    refine (measureReal_union_le _ _).trans ((add_le_add
      (count_tail hd false _) (count_tail hd true _)).trans ?_)
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one,
      show -(K * ((k : ℝ) + 1)) = ((k : ℝ) + 1) * (-K) by ring]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [bad_succ]
    have hb (b : Bool) := (step_bound hd b (bad_meas K (k+1) n)).trans
      (mul_le_mul_of_nonneg_left (ih (k+1)) hd)
    refine (measureReal_union_le _ _).trans ((add_le_add (hb false) (hb true)).trans ?_)
    exact le_of_eq (by ring)

private theorem all_bound (hd : 0 ≤ d) (hK : 2*d*Real.exp (-K) ≤ 1/2) :
    (law d).real {ω | ¬ Good K ω} ≤ 4*Real.exp (d*Real.exp 1) * Real.exp (-K) := by
  have hu : {ω | ¬ Good K ω} ⊆ ⋃ n, bad K 0 n := by
    intro ω h
    exact Set.mem_iUnion.mpr (not_forall.mp h)
  have hs := (hasSum_geometric_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).mul_left (2*Real.exp (d*Real.exp 1)*Real.exp (-K))
  have hc : 4*Real.exp (d*Real.exp 1) * Real.exp (-K) =
      2*Real.exp (d*Real.exp 1)*Real.exp (-K)*(1-1/2)⁻¹ := by ring
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [hc, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hp := pow_le_pow_left₀ (by positivity) hK n
  refine (generation_bound hd K 0 n).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
  exact le_of_eq (by ring)

/-- With probability one a single finite positive coefficient controls
the degrees of all present vertices, uniformly over every generation. -/
theorem good_ae (hd : 1 < d) : ∀ᵐ ω ∂law d, ∃ K : ℝ, 0 < K ∧ Good K ω := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero
  have hsmall : ∀ᶠ K : ℝ in atTop, 2*d*Real.exp (-K) ≤ 1/2 :=
    (ht.const_mul (2*d)).eventually_le_const (by norm_num)
  have hl := ht.const_mul (4 * Real.exp (d*Real.exp 1))
  rw [mul_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with K hp hk
  refine (measureReal_mono ?_).trans (all_bound (zero_lt_one.trans hd).le hk)
  exact fun ω h hg => h ⟨K, hp, hg⟩

end
end SpectralEdge.TreeSpace
