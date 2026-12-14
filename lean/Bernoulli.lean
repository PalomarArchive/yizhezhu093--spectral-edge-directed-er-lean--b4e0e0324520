module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic

@[expose] public section

namespace SpectralEdge.Bernoulli
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
open Classical in
section

abbrev Ω (n : ℕ) := (Fin n × Fin n) → Bool

def prob (d : ℝ) (n : ℕ) : ℝ := max 0 (min 1 (d / n))

theorem prob_nonneg (d : ℝ) (n : ℕ) : 0 ≤ prob d n := le_max_left _ _

theorem prob_le (d : ℝ) (n : ℕ) : prob d n ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

def bit (d : ℝ) (n : ℕ) : Measure Bool :=
  ENNReal.ofReal (prob d n) • Measure.dirac true +
  ENNReal.ofReal (1 - prob d n) • Measure.dirac false

instance bit_probability (d : ℝ) (n : ℕ) : IsProbabilityMeasure (bit d n) := by
  constructor
  simp only [bit, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add (prob_nonneg d n) (sub_nonneg.mpr (prob_le d n)),
    add_sub_cancel, ENNReal.ofReal_one]

def law (d : ℝ) (n : ℕ) : Measure (Ω n) :=
  Measure.pi (fun _ : Fin n × Fin n => bit d n)

instance law_probability (d : ℝ) (n : ℕ) : IsProbabilityMeasure (law d n) := by
  unfold law
  infer_instance

variable {n : ℕ}

def matrix (ω : Ω n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if ω (i,j) then 1 else 0

def zeroRows (ω : Ω n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∀ j, matrix ω i j = 0)).card

theorem prob_eq {d : ℝ} (hd : 0 ≤ d) (hn : d ≤ n) (hn' : 0 < n) :
    prob d n = d / n := by
  unfold prob
  rw [min_eq_right ((div_le_one (by positivity : 0 < (n : ℝ))).mpr hn),
      max_eq_right (by positivity)]

theorem bit_true (d : ℝ) (n : ℕ) :
    bit d n {true} = ENNReal.ofReal (prob d n) := by
  simp [bit]

theorem bit_false (d : ℝ) (n : ℕ) :
    bit d n {false} = ENNReal.ofReal (1-prob d n) := by
  simp [bit]

theorem marginal (d : ℝ) (k : Fin n × Fin n) :
    (law d n).map (fun ω => ω k) = bit d n := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply k) hs]
  have he : (fun ω : Ω n => ω k) ⁻¹' s =
      Set.univ.pi (fun i : Fin n × Fin n => if i = k then s else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h i
      by_cases hi : i = k
      · simpa [hi] using h
      · simp only [if_neg hi, Set.mem_univ]
    · intro h
      simpa using h k
  rw [he, law, Measure.pi_pi]
  simp only [apply_ite (bit d n), measure_univ, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem independent_bits (d : ℝ) (n : ℕ) :
    iIndepFun (fun k : Fin n × Fin n => fun ω : Ω n => ω k) (law d n) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply k).aemeasurable)]
  change Measure.map id (law d n) = _
  simp_rw [marginal, Measure.map_id]
  rfl

theorem independent_entries (d : ℝ) (n : ℕ) :
    iIndepFun (fun k : Fin n × Fin n => fun ω : Ω n => matrix ω k.1 k.2) (law d n) :=
  (independent_bits d n).comp (fun _ b => if b then (1 : ℂ) else 0)
    (fun _ => measurable_of_countable _)

theorem entry_one (d : ℝ) (i j : Fin n) :
    law d n {ω | matrix ω i j = 1} = ENNReal.ofReal (prob d n) := by
  rw [← bit_true, ← marginal d (i,j), Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  congr 1
  ext ω
  simp [matrix]

theorem entry_zero (d : ℝ) (i j : Fin n) :
    law d n {ω | matrix ω i j = 0} = ENNReal.ofReal (1-prob d n) := by
  rw [← bit_false, ← marginal d (i,j), Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  congr 1
  ext ω
  simp [matrix]

def emptyRow (i : Fin n) : Set (Ω n) :=
  {ω | ∀ j, matrix ω i j = 0}

theorem row_probability (d : ℝ) (i : Fin n) :
    (law d n).real (emptyRow i) = (1 - prob d n)^n := by
  have he : emptyRow i = Set.univ.pi (fun k : Fin n × Fin n =>
      if k.1 = i then ({false} : Set Bool) else Set.univ) := by
    ext ω
    simp only [emptyRow, Set.mem_pi, Set.mem_univ, forall_const, Prod.forall]
    constructor
    · intro h a b
      by_cases ha : a = i
      · simp [ha]
        simpa [matrix] using (show matrix ω i b = 0 from h b)
      · simp only [if_neg ha, Set.mem_univ]
    · intro h j
      simpa [matrix] using h i j
  rw [measureReal_def, he, law, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [apply_ite (bit d n), measure_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_univ, if_true,
    bit_false, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_le d n))]

def rowIndicator (i : Fin n) : Ω n → ℝ :=
  (emptyRow i).indicator 1

theorem rowIndicator_apply (ω : Ω n) (i : Fin n) :
    rowIndicator i ω = if ∀ j, matrix ω i j = 0 then 1 else 0 := by
  simp only [rowIndicator, emptyRow, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]

theorem row_sum (ω : Ω n) :
    (∑ i : Fin n, rowIndicator i) ω = (zeroRows ω : ℝ) := by
  rw [Finset.sum_apply]
  simp only [rowIndicator_apply, Finset.sum_boole, zeroRows]

theorem rowLp (d : ℝ) (i : Fin n) : MemLp (rowIndicator i) 2 (law d n) :=
  memLp_indicator_const 2 (MeasurableSet.of_discrete (s := emptyRow i)).nullMeasurableSet 1
    (Or.inr (measure_ne_top _ _))

theorem row_mean (d : ℝ) (i : Fin n) :
    (∫ ω, rowIndicator i ω ∂law d n) = (1-prob d n)^n := by
  unfold rowIndicator
  rw [integral_indicator_one (MeasurableSet.of_discrete (s := emptyRow i)), row_probability]

theorem independent_rows (d : ℝ) {i j : Fin n} (hne : i ≠ j) :
    IndepFun (rowIndicator i) (rowIndicator j) (law d n) := by
  let S (k : Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = k)
  have hd : Disjoint (S i) (S j) := by
    refine Finset.disjoint_left.mpr fun p hp hq => hne ?_
    exact (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2
  have h := (independent_bits d n).indepFun_finset (S i) (S j) hd
    (fun k => measurable_pi_apply k)
  let test (k : Fin n) (r : ↥(S k) → Bool) : ℝ :=
    if ∀ l : Fin n, r ⟨(k,l), by simp [S]⟩ = false then 1 else 0
  have he (k : Fin n) :
      rowIndicator k = test k ∘ (fun (ω : Ω n) (p : ↥(S k)) => ω p) := by
    ext ω
    simp [rowIndicator_apply, test, matrix]
  rw [he i, he j]
  exact h.comp (measurable_of_countable _) (measurable_of_countable _)

theorem zeroRowsLp (d : ℝ) (n : ℕ) : MemLp (fun ω => (zeroRows ω : ℝ)) 2 (law d n) := by
  simp_rw [← row_sum]
  exact memLp_finsetSum' _ fun i _ => rowLp d i

theorem zeroRows_mean (d : ℝ) (n : ℕ) :
    (∫ ω, (zeroRows ω : ℝ) ∂law d n) = n * (1-prob d n)^n := by
  simp_rw [← row_sum, Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (rowLp d i).integrable one_le_two)]
  simp [row_mean]

theorem rowVariance (d : ℝ) (i : Fin n) :
    variance (rowIndicator i) (law d n) = (1-prob d n)^n * (1 - (1-prob d n)^n) := by
  have hsq : rowIndicator i ^ 2 = rowIndicator i := by
    ext ω
    rw [Pi.pow_apply, rowIndicator_apply]
    split <;> norm_num
  rw [variance_eq_sub (rowLp d i), hsq, row_mean]
  ring

theorem zeroRows_variance (d : ℝ) (n : ℕ) :
    variance (fun ω => (zeroRows ω : ℝ)) (law d n) =
      n * ((1-prob d n)^n * (1 - (1-prob d n)^n)) := by
  simp_rw [← row_sum]
  rw [IndepFun.variance_sum (X := rowIndicator) (s := Finset.univ)
    (fun i _ => rowLp d i) (fun i _ j _ h => independent_rows d h)]
  simp [rowVariance]

theorem zeroRows_variance_le (d : ℝ) (n : ℕ) :
    variance (fun ω => (zeroRows ω : ℝ)) (law d n) ≤ n := by
  rw [zeroRows_variance]
  have h (p : ℝ) : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1/2)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h _)

theorem zeroRows_tail (d : ℝ) {ε : ℝ} (hε : 0 < ε) (hn : 0 < n) :
    law d n {ω | ε < |(zeroRows ω : ℝ) / n - (1-prob d n)^n|} ≤
      ENNReal.ofReal (1 / ε^2 / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := meas_ge_le_variance_div_sq (zeroRowsLp d n) (mul_pos hε hn')
  rw [zeroRows_mean] at h
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    change ε < |(zeroRows ω : ℝ)/n - (1 - prob d n)^n| at hω
    change ε*n ≤ |(zeroRows ω : ℝ) - n*(1 - prob d n)^n|
    have ht := mul_lt_mul_of_pos_right hω hn'
    rw [← abs_of_pos hn', ← abs_mul] at ht
    simpa [abs_of_pos hn', sub_mul, hn'.ne', mul_comm ((1 - prob d n)^n)] using ht.le
  · refine (div_le_div_of_nonneg_right (zeroRows_variance_le d n) (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp)

theorem row_prob_limit {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun n : ℕ => (1 - prob d n)^n) atTop (𝓝 (Real.exp (-d))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-d)).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d),
    eventually_gt_atTop (0 : ℕ)] with n hdn hn
  rw [prob_eq hd hdn hn, neg_div, sub_eq_add_neg]

theorem zeroRows_concentration {d : ℝ} (hd : 1 < d) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => law d n {ω | ε < |(zeroRows ω : ℝ) / n - Real.exp (-d)|})
      atTop (𝓝 0) := by
  have he : 0 < ε/2 := half_pos hε
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (ε/2)^2 / n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (ε/2)^2 / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [Metric.tendsto_nhds.mp (row_prob_limit (zero_lt_one.trans hd).le) _ he,
    eventually_gt_atTop (0 : ℕ)] with n hc hn
  refine (measure_mono ?_).trans (zeroRows_tail d he hn)
  intro ω hω
  change ε < |(zeroRows ω : ℝ) / n - Real.exp (-d)| at hω
  change ε/2 < |(zeroRows ω : ℝ) / n - (1-prob d n)^n|
  rw [Real.dist_eq] at hc
  linarith [abs_sub_le ((zeroRows ω : ℝ) / n) ((1-prob d n)^n) (Real.exp (-d))]



end
end
end SpectralEdge.Bernoulli
