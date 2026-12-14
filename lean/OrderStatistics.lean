module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal

/-!
# Section 1: the spectral edge as an order statistic

The inputs here are the ordered eigenvalue lists (multiplicities included),
the limiting measure, and the test-function and upper-tail estimates.
The law generating the lists is not used. All probability limits refer to
actual measures, with a common underlying probability space.

We use zero-based indices: the second eigenvalue has index `1`.
-/

namespace SpectralEdge.OrderStatistics

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An ordered list of n complex numbers for each outcome and each size. -/
abbrev Lists (Ω : Type*) := (n : ℕ) → Ω → Fin n → ℂ

/-- Only the first n indices are used. The padding is irrelevant for fixed j
as soon as n > j. -/
def modulus (L : Lists Ω) (n : ℕ) (ω : Ω) (j : ℕ) : ℝ :=
  if h : j < n then ‖L n ω ⟨j, h⟩‖ else 0

def Sorted (L : Lists Ω) : Prop :=
  ∀ n ω, Antitone (fun i => ‖L n ω i‖)

/-- Integral of a test function against the empirical spectral measure. -/
def empirical (L : Lists Ω) (f : ℂ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, f (L n ω i)) / (n : ℝ)

/-- Weak convergence in probability, tested on continuous functions in [0,1]. -/
def WeakInProbability (P : Measure Ω) (L : Lists Ω) (μ : Measure ℂ) : Prop :=
  (∀ n i, Measurable (fun ω => L n ω i)) ∧
  ∀ f : ℂ → ℝ, Continuous f → (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
    ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => P {ω | δ < |empirical L f n ω - ∫ z, f z ∂μ|}) atTop (𝓝 0)

/-- The literature input for the second largest modulus. -/
def UpperTail (P : Measure Ω) (L : Lists Ω) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | R + ε < modulus L n ω 1}) atTop (𝓝 0)

variable {L : Lists Ω} {P : Measure Ω} {μ : Measure ℂ} {R : ℝ}

/-- A continuous test vanishing exactly on the closed disk of radius r
(if r < 0 this disk is empty). -/
def cutoff (r : ℝ) (z : ℂ) : ℝ := min 1 (max 0 (‖z‖ - r))

theorem cutoff_continuous (r : ℝ) : Continuous (cutoff r) := by
  unfold cutoff
  fun_prop

theorem cutoff_bounds (r : ℝ) (z : ℂ) : 0 ≤ cutoff r z ∧ cutoff r z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem cutoff_zero {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) : cutoff r z = 0 := by
  simp [cutoff, max_eq_left (sub_nonpos.mpr hz)]

/-- A support point beyond r gives positive limiting test integral. -/
theorem cutoff_integral_pos [IsProbabilityMeasure μ] {z : ℂ} {r : ℝ}
    (hz : ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) (hr : r < ‖z‖) :
    0 < ∫ w, cutoff r w ∂μ := by
  have hi : Integrable (cutoff r) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      (cutoff_continuous r).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds r w).1]
    exact (cutoff_bounds r w).2
  apply (integral_pos_iff_support_of_nonneg (fun w => (cutoff_bounds r w).1) hi).2
  refine (hz (‖z‖ - r) (sub_pos.mpr hr)).trans_le (measure_mono ?_)
  intro w hw
  have hdist : ‖z - w‖ < ‖z‖ - r := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hw
  have hwr : r < ‖w‖ := by linarith [norm_sub_norm_le z w]
  exact ne_of_gt (lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr hwr)))

omit [MeasurableSpace Ω] in
theorem modulus_order (hs : Sorted L) {n i j : ℕ} (ω : Ω) (hij : i ≤ j)
    (hj : j < n) : modulus L n ω j ≤ modulus L n ω i := by
  simp only [modulus, dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
  exact hs n ω (show (⟨i, lt_of_le_of_lt hij hj⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)

omit [MeasurableSpace Ω] in
/-- If the j-th modulus is at most r, only the first j terms of the
zero-based list can contribute. This is a sample-wise estimate. -/
theorem empirical_le_of_modulus_le (hs : Sorted L) {n j : ℕ} (hj : j < n)
    {ω : Ω} {r : ℝ} (h : modulus L n ω j ≤ r) :
    empirical L (cutoff r) n ω ≤ (j : ℝ) / n := by
  unfold empirical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_fin_eq_sum_range]
  let g (i : ℕ) := if hi : i < n then cutoff r (L n ω ⟨i, hi⟩) else 0
  change ∑ i ∈ Finset.range n, g i ≤ (j : ℝ)
  have hsum : ∑ i ∈ Finset.range j, g i = ∑ i ∈ Finset.range n, g i := by
    apply Finset.sum_subset (Finset.range_mono hj.le)
    intro i hi hij
    have hin := Finset.mem_range.mp hi
    have hji := le_of_not_gt (mt Finset.mem_range.mpr hij)
    have hle := (modulus_order hs ω hji hin).trans h
    rw [modulus, dif_pos hin] at hle
    exact (dif_pos hin).trans (cutoff_zero hle)
  rw [← hsum]
  have hg : ∀ i ∈ Finset.range j, g i ≤ (1 : ℝ) := by
    intro i hi
    dsimp [g]
    rw [dif_pos ((Finset.mem_range.mp hi).trans hj)]
    exact (cutoff_bounds _ _).2
  simpa using (Finset.sum_le_card_nsmul (Finset.range j) g 1 hg)

/-- Each fixed index must clear every cutoff lying below a point of the
limiting support. No upper bound on the eigenvalues is needed here. -/
theorem lower_tail [IsProbabilityMeasure μ] (hs : Sorted L)
    (hw : WeakInProbability P L μ) {r : ℝ} {z : ℂ}
    (hz : ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) (hr : r < ‖z‖)
    (j : ℕ) :
    Tendsto (fun n => P {ω | modulus L n ω j ≤ r}) atTop (𝓝 0) := by
  let c := ∫ w, cutoff r w ∂μ
  have hc : 0 < c := cutoff_integral_pos hz hr
  have hsmall : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hj := hsmall.eventually_lt_const (half_pos hc)
  have hbad := hw.2 (cutoff r) (cutoff_continuous r) (cutoff_bounds r)
    (c / 2) (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop j, hj] with n hn hjn
  apply measure_mono
  intro ω hω
  have htest : empirical L (cutoff r) n ω < c / 2 :=
    (empirical_le_of_modulus_le hs hn hω).trans_lt hjn
  change c / 2 < |empirical L (cutoff r) n ω - c|
  exact lt_abs.mpr (Or.inr (by linarith))

/-- Outer containment follows from the upper-tail estimate at index 1,
using the same cutoff rather than a subsequence argument. -/
theorem outer_containment [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hs : Sorted L) (hw : WeakInProbability P L μ) (hu : UpperTail P L R)
    (z : ℂ) (hz : ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) :
    ‖z‖ ≤ R := by
  by_contra! h
  let ε := (‖z‖ - R) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  have hh : R + ε < ‖z‖ := by dsimp [ε]; linarith
  have hlim := (lower_tail hs hw hz hh 1).add (hu ε hε)
  have hfalse : (1 : ℝ≥0∞) ≤ 0 + 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    apply le_trans _ (measure_union_le _ _)
    rw [← measure_univ (μ := P)]
    exact measure_mono (fun ω _ => le_or_gt (modulus L n ω 1) (R + ε))
  simp at hfalse

/-- Fixed-index spectral edge. The input is the lower inclusion for the
support (in fact, a single point of modulus R suffices).
Take R = √d and j = k − 1 for the k-th eigenvalue in the paper. -/
theorem spectral_edge [IsProbabilityMeasure μ]
    (hR : 0 < R) (hs : Sorted L) (hw : WeakInProbability P L μ)
    (hu : UpperTail P L R)
    (hsupp : ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε))
    (j : ℕ) (hj : 1 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε < |modulus L n ω j - R|}) atTop (𝓝 0) := by
  have heq : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hlo := lower_tail hs hw (hsupp R heq.le)
    (show R - ε < ‖(R : ℂ)‖ by rw [heq]; linarith) j
  have hlim := hlo.add (hu ε hε)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  change modulus L n ω j ≤ R - ε ∨ R + ε < modulus L n ω 1
  change ε < |modulus L n ω j - R| at hω
  rcases lt_abs.mp hω with h | h
  · exact Or.inr ((show R + ε < modulus L n ω j by linarith).trans_le
      (modulus_order hs ω hj hn))
  · exact Or.inl (by linarith)

/-- The fixed-index conclusion in Mathlib's convergence-in-measure API. -/
theorem spectral_edge_in_measure [IsProbabilityMeasure μ]
    (hR : 0 < R) (hs : Sorted L) (hw : WeakInProbability P L μ)
    (hu : UpperTail P L R)
    (hsupp : ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε))
    (j : ℕ) (hj : 1 ≤ j) :
    TendstoInMeasure P (fun n ω => modulus L n ω j) atTop (fun _ => R) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim := spectral_edge hR hs hw hu hsupp j hj (ε/2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards with n
  apply measure_mono
  intro ω hω
  change ε ≤ ‖modulus L n ω j - R‖ at hω
  rw [Real.norm_eq_abs] at hω
  exact lt_of_lt_of_le (half_lt_self hε) hω

/-- Fraction of eigenvalues in a prescribed set, multiplicities included. -/
def fraction (L : Lists Ω) (s : Set ℂ) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => L n ω i ∈ s)).card : ℝ) / n

omit [MeasurableSpace Ω] in
theorem fraction_eq (L : Lists Ω) (s : Set ℂ) (n : ℕ) (ω : Ω) :
    fraction L s n ω = empirical L (s.indicator (fun _ => 1)) n ω := by
  classical
  simp only [fraction, empirical, Set.indicator, ← Finset.sum_filter]
  simp

omit [MeasurableSpace Ω] in
theorem empirical_mono {f g : ℂ → ℝ} (h : ∀ z, f z ≤ g z) (n : ℕ) (ω : Ω) :
    empirical L f n ω ≤ empirical L g n ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

/-- A fixed *positive proportion* of the list exceeds r with high probability.
Here the entries need not even be sorted. -/
theorem positive_proportion [IsProbabilityMeasure μ]
    (hw : WeakInProbability P L μ) {r : ℝ} {z : ℂ}
    (hz : ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) (hr : r < ‖z‖) :
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => P {ω | fraction L {w | r < ‖w‖} n ω < b}) atTop (𝓝 0) := by
  let c := ∫ w, cutoff r w ∂μ
  have hc : 0 < c := cutoff_integral_pos hz hr
  refine ⟨c / 2, half_pos hc, ?_⟩
  have hbad := hw.2 (cutoff r) (cutoff_continuous r) (cutoff_bounds r)
    (c / 2) (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards with n
  apply measure_mono
  intro ω hω
  have hle : empirical L (cutoff r) n ω ≤ fraction L {w | r < ‖w‖} n ω := by
    rw [fraction_eq]
    apply empirical_mono
    intro w
    by_cases hw' : r < ‖w‖
    · simp only [Set.indicator, Set.mem_setOf_eq, if_pos hw']
      exact (cutoff_bounds r w).2
    · simp [Set.indicator, hw', cutoff_zero (not_lt.mp hw')]
  have htest : empirical L (cutoff r) n ω < c / 2 := hle.trans_lt hω
  change c / 2 < |empirical L (cutoff r) n ω - c|
  exact lt_abs.mpr (Or.inr (by linarith))

/-- A lower bound on the zero fraction passes to the limit. For the paper,
B is the number of zero rows, the deterministic bound is rank-nullity, and
the input on B/n is the Bernoulli row law of large numbers. -/
theorem zero_atom_of_count [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hw : WeakInProbability P L μ)
    (B : ℕ → Ω → ℕ) (b : ℝ)
    (hB : ∀ n ω, (B n ω : ℝ) / n ≤ fraction L {0} n ω)
    (hconv : TendstoInMeasure P (fun n ω => (B n ω : ℝ) / n) atTop (fun _ => b)) :
    b ≤ μ.real {0} := by
  let f (k : ℕ) (z : ℂ) := max 0 (1 - (k : ℝ) * ‖z‖)
  have hcont (k : ℕ) : Continuous (f k) := by unfold f; fun_prop
  have hbds (k : ℕ) (z : ℂ) : 0 ≤ f k z ∧ f k z ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  have hmajor (k : ℕ) (n : ℕ) (ω : Ω) :
      (B n ω : ℝ) / n ≤ empirical L (f k) n ω := by
    apply (hB n ω).trans
    rw [fraction_eq]
    apply empirical_mono
    intro z
    by_cases hz : z = 0
    · simp [hz, f]
    · simp only [Set.indicator, Set.mem_singleton_iff, if_neg hz]
      exact (hbds k z).1
  have hlower (k : ℕ) : b ≤ ∫ z, f k z ∂μ := by
    refine le_of_not_gt fun h => ?_
    let c := ∫ z, f k z ∂μ
    let δ := (b - c) / 3
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
    have hlim := ((tendstoInMeasure_iff_norm.mp hconv) δ hδ).add
      (hw.2 (f k) (hcont k) (hbds k) δ hδ)
    have hfalse : (1 : ℝ≥0∞) ≤ 0 + 0 := by
      apply ge_of_tendsto hlim
      filter_upwards with n
      apply le_trans _ (measure_union_le _ _)
      rw [← measure_univ (μ := P)]
      apply measure_mono
      intro ω _
      change δ ≤ ‖(B n ω : ℝ) / n - b‖ ∨ δ < |empirical L (f k) n ω - c|
      rw [Real.norm_eq_abs]
      by_cases hd : δ ≤ |(B n ω : ℝ) / n - b|
      · exact Or.inl hd
      · have ht := (abs_lt.mp (not_le.mp hd)).1
        right
        apply lt_abs.mpr
        left
        dsimp [δ] at ht hδ ⊢
        linarith [hmajor k n ω]
    simp at hfalse
  have hlim : Tendsto (fun k => ∫ z, f k z ∂μ) atTop (𝓝 (μ.real {0})) := by
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℂ))]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (hcont k).aestronglyMeasurable) (integrable_const (1 : ℝ)) ?_ ?_
    · intro k
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hbds k z).1]
      exact (hbds k z).2
    · filter_upwards with z
      apply EventuallyEq.tendsto
      by_cases hz : z = 0
      · filter_upwards with k
        simp [f, hz]
      · have hp := norm_pos_iff.mpr hz
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (eventually_ge_atTop (1 / ‖z‖))] with k hk
        have hh : 1 ≤ (k : ℝ) * ‖z‖ := (div_le_iff₀ hp).mp hk
        simp only [Set.indicator, Set.mem_singleton_iff, if_neg hz]
        exact max_eq_left (sub_nonpos.mpr hh)
  exact ge_of_tendsto hlim (Eventually.of_forall hlower)

end
end SpectralEdge.OrderStatistics
