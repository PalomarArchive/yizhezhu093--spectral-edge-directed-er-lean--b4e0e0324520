module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

/-!
# Section 7: truncation of moments of random singular-value laws

Here ν n ω is the empirical singular law at a fixed shift and μ is its weak
limit. All measures are on ℝ. For the logarithmic part the laws are
supported on [0,∞). The finite matrix expansion, convergence of the bounded
tests and the separate small-singular-value estimate are not asserted here.
-/

namespace SpectralEdge.Truncation

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bounded-test input. Measurability is included to take expectations. -/
def WeakLimit (P : Measure Ω) (ν : ℕ → Ω → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) →
    (∀ n, AEStronglyMeasurable (fun ω => ∫ x, f x ∂(ν n ω)) P) ∧
    TendstoInMeasure P (fun n ω => ∫ x, f x ∂(ν n ω)) atTop
      (fun _ => ∫ x, f x ∂μ)

def power (k : ℕ) (x : ℝ) : ℝ := (x ^ 2) ^ k

theorem power_eq (k : ℕ) (x : ℝ) : power k x = x ^ (2 * k) :=
  (pow_mul x 2 k).symm

theorem power_nonneg (k : ℕ) (x : ℝ) : 0 ≤ power k x := pow_nonneg (sq_nonneg x) k

def capped (k : ℕ) (R x : ℝ) : ℝ := min (power k x) (power k R)

theorem capped_continuous (k : ℕ) (R : ℝ) : Continuous (capped k R) := by
  unfold capped power
  fun_prop

theorem capped_nonneg (k : ℕ) (R x : ℝ) : 0 ≤ capped k R x :=
  le_min (power_nonneg k x) (power_nonneg k R)

theorem capped_bound (k : ℕ) (R x : ℝ) : ‖capped k R x‖ ≤ power k R := by
  rw [Real.norm_eq_abs, abs_of_nonneg (capped_nonneg _ _ _)]
  exact min_le_right _ _

theorem capped_integrable (k : ℕ) (R : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (capped k R) μ :=
  (integrable_const (power k R)).mono' (capped_continuous k R).aestronglyMeasurable
    (Eventually.of_forall (capped_bound k R))

theorem pointwise_tail (k : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ power k x - capped k R x ∧
      power k x - capped k R x ≤ power (k+1) x / R^2 := by
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  rcases le_total (x^2) (R^2) with hx | hx
  · have hh : power k x ≤ power k R := pow_le_pow_left₀ (sq_nonneg _) hx _
    rw [capped, min_eq_left hh, sub_self]
    exact div_nonneg (power_nonneg _ _) (sq_nonneg _)
  · apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    calc
      _ ≤ power k x * R^2 := mul_le_mul_of_nonneg_right
        (sub_le_self _ (capped_nonneg _ _ _)) (sq_nonneg _)
      _ ≤ power k x * x^2 := mul_le_mul_of_nonneg_left hx (power_nonneg _ _)
      _ = power (k+1) x := (pow_succ (x^2) k).symm

theorem integral_tail {k : ℕ} {R : ℝ} (hR : 0 < R) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hk : Integrable (power k) μ) (hk' : Integrable (power (k+1)) μ) :
    let Δ := (∫ x, power k x ∂μ) - ∫ x, capped k R x ∂μ
    0 ≤ Δ ∧ Δ ≤ (∫ x, power (k+1) x ∂μ) / R^2 := by
  dsimp only
  rw [← integral_sub hk (capped_integrable k R μ), ← integral_div]
  exact ⟨integral_nonneg (fun x => (pointwise_tail k hR x).1),
    integral_mono (hk.sub (capped_integrable k R μ)) (hk'.div_const _)
      (fun x => (pointwise_tail k hR x).2)⟩

variable {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Ω → Measure ℝ} [∀ n ω, IsProbabilityMeasure (ν n ω)]
    {μ : Measure ℝ}

/-- Bounded convergence in probability implies convergence of expectations.
Along every subsequence, use dominated convergence on an almost surely
convergent further subsequence. -/
theorem expectation_of_bounded {Y : ℕ → Ω → ℝ} {c B : ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (Y n) P) (hbd : ∀ n ω, ‖Y n ω‖ ≤ B)
    (h : TendstoInMeasure P Y atTop (fun _ => c)) :
    Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 c) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, _, hae⟩ := (h.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have ht := tendsto_integral_of_dominated_convergence
    (μ := P) (F := fun n => Y (ns (ms n))) (f := fun _ => c)
    (fun _ => B) (fun _ => hmeas _) (integrable_const B)
    (fun _ => Eventually.of_forall (hbd _)) hae
  simpa using ht

theorem bounded_test_expectations (hw : WeakLimit P ν μ) (k : ℕ) (R : ℝ) :
    (∀ n, Integrable (fun ω => ∫ x, capped k R x ∂(ν n ω)) P) ∧
    Tendsto (fun n => ∫ ω, ∫ x, capped k R x ∂(ν n ω) ∂P) atTop
      (𝓝 (∫ x, capped k R x ∂μ)) := by
  obtain ⟨hmeas, hlim⟩ := hw (capped k R) (capped_continuous k R) ⟨_, capped_bound k R⟩
  have hb (n : ℕ) (ω : Ω) : ‖∫ x, capped k R x ∂(ν n ω)‖ ≤ power k R := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (capped_nonneg k R))]
    have hh := integral_mono (capped_integrable k R (ν n ω)) (integrable_const (power k R))
      (show capped k R ≤ fun _ => power k R from fun _ => min_le_right _ _)
    simpa using hh
  exact ⟨fun n => (integrable_const (power k R)).mono' (hmeas n) (Eventually.of_forall (hb n)),
    expectation_of_bounded hmeas hb hlim⟩

/-- The expected finite moment, with both levels of integrability made explicit. -/
def Expected (P : Measure Ω) (ν : ℕ → Ω → Measure ℝ) (k n : ℕ) : ℝ :=
  ∫ ω, ∫ x, power k x ∂(ν n ω) ∂P

def FiniteMoment (P : Measure Ω) (ν : ℕ → Ω → Measure ℝ) (k : ℕ) : Prop :=
  (∀ n ω, Integrable (power k) (ν n ω)) ∧
  (∀ n, Integrable (fun ω => ∫ x, power k x ∂(ν n ω)) P)

/-- The estimate in the paper after taking the expectation over the matrix. -/
theorem expected_tail {k : ℕ} {R C : ℝ} (hR : 0 < R) (n : ℕ)
    (hw : WeakLimit P ν μ) (hk : FiniteMoment P ν k) (hk' : FiniteMoment P ν (k+1))
    (hC : Expected P ν (k+1) n ≤ C) :
    let Δ := Expected P ν k n - ∫ ω, ∫ x, capped k R x ∂(ν n ω) ∂P
    0 ≤ Δ ∧ Δ ≤ C / R^2 := by
  have hc := (bounded_test_expectations hw k R).1 n
  dsimp only [Expected]
  rw [← integral_sub (hk.2 n) hc]
  have htail (ω : Ω) := integral_tail hR (hk.1 n ω) (hk'.1 n ω)
  refine ⟨integral_nonneg (fun ω => (htail ω).1), ?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right hC (sq_nonneg R))
  unfold Expected
  rw [← integral_div]
  exact integral_mono ((hk.2 n).sub hc) ((hk'.2 n).div_const _)
    (fun ω => (htail ω).2)

/-- First let n tend to infinity with the cutoff held fixed, then let
the cutoff tend to infinity. No moment of μ is assumed. -/
theorem capped_limit {k : ℕ} {C m : ℝ} (hw : WeakLimit P ν μ)
    (hk : FiniteMoment P ν k) (hk' : FiniteMoment P ν (k+1))
    (hC : ∀ n, Expected P ν (k+1) n ≤ C)
    (hm : Tendsto (Expected P ν k) atTop (𝓝 m)) :
    Tendsto (fun j : ℕ => ∫ x, capped k j x ∂μ) atTop (𝓝 m) := by
  have hbound (j : ℕ) (hj : 0 < j) :
      let I := ∫ x, capped k j x ∂μ
      0 ≤ m - I ∧ m - I ≤ C / (j : ℝ)^2 := by
    have ht := hm.sub (bounded_test_expectations hw k j).2
    have h (n : ℕ) := expected_tail (show (0 : ℝ) < j by exact_mod_cast hj)
      n hw hk hk' (hC n)
    exact ⟨ge_of_tendsto ht (Eventually.of_forall fun n => (h n).1),
      le_of_tendsto ht (Eventually.of_forall fun n => (h n).2)⟩
  have hdiv : Tendsto (fun j : ℕ => C / (j : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlow : Tendsto (fun j : ℕ => m - C / (j : ℝ)^2) atTop (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with j hj
    exact sub_le_comm.mp (hbound j hj).2
  · filter_upwards [eventually_gt_atTop 0] with j hj
    exact sub_nonneg.mp (hbound j hj).1

/-- Monotone convergence is applied to the extended nonnegative integral.
In particular the conclusion includes integrability, not just an equality
of Bochner integrals with their nonintegrable default value. -/
theorem remove_caps [IsProbabilityMeasure μ] {k : ℕ} {m : ℝ}
    (hc : Tendsto (fun j : ℕ => ∫ x, capped k j x ∂μ) atTop (𝓝 m)) :
    Integrable (power k) μ ∧ (∫ x, power k x ∂μ) = m := by
  have hm : 0 ≤ m := ge_of_tendsto hc
    (Eventually.of_forall fun j => integral_nonneg (capped_nonneg k j))
  let F (j : ℕ) (x : ℝ) := ENNReal.ofReal (capped k j x)
  have hmono (x : ℝ) : Monotone (fun j => F j x) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min le_rfl
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hij) 2) _
  have hpt (x : ℝ) : Tendsto (fun j => F j x) atTop (𝓝 (ENNReal.ofReal (power k x))) := by
    apply EventuallyEq.tendsto
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |x|)] with j hj
    have hh : power k x ≤ power k (j : ℝ) := by
      apply pow_le_pow_left₀ (sq_nonneg _)
      simpa using pow_le_pow_left₀ (abs_nonneg _) hj 2
    exact congrArg ENNReal.ofReal (min_eq_left hh)
  have hlim : Tendsto (fun j => ∫⁻ x, F j x ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (power k x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun j =>
      (capped_continuous k j).measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall hmono) (Eventually.of_forall hpt)
  have hreal : Tendsto (fun j => ∫⁻ x, F j x ∂μ) atTop (𝓝 (ENNReal.ofReal m)) := by
    apply (ENNReal.tendsto_ofReal hc).congr'
    filter_upwards with j
    exact ofReal_integral_eq_lintegral_ofReal (capped_integrable k j μ)
      (Eventually.of_forall (capped_nonneg k j))
  have heq := tendsto_nhds_unique hlim hreal
  have hnn : 0 ≤ᵐ[μ] power k := Eventually.of_forall (power_nonneg k)
  have hi : Integrable (power k) μ := by
    have hct : Continuous (power k) := by unfold power; fun_prop
    refine ⟨hct.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [heq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (power_nonneg k)) hm).mp
  exact (ofReal_integral_eq_lintegral_ofReal hi hnn).trans heq

/-- Equation (7.6): recovery of the limiting even moment. -/
theorem shifted_limit_moment [IsProbabilityMeasure μ] {k : ℕ} {C m : ℝ}
    (hw : WeakLimit P ν μ) (hk : FiniteMoment P ν k) (hk' : FiniteMoment P ν (k+1))
    (hC : ∀ n, Expected P ν (k+1) n ≤ C)
    (hm : Tendsto (Expected P ν k) atTop (𝓝 m)) :
    Integrable (fun x : ℝ => x ^ (2*k)) μ ∧ (∫ x, x ^ (2*k) ∂μ) = m := by
  have hp : power k = (fun x : ℝ => x ^ (2*k)) := funext (power_eq k)
  rw [← hp]
  exact remove_caps (capped_limit hw hk hk' hC hm)

/-! ## Large and small singular values -/

/-- Mathlib's real logarithm is zero at zero. This extended version instead
assigns |log 0| = ∞, so a singular matrix is not silently discarded. -/
def absLog (x : ℝ) : ℝ≥0∞ :=
  if x = 0 then ⊤ else ENNReal.ofReal |Real.log x|

def smallLog (R x : ℝ) : ℝ≥0∞ :=
  if x < Real.exp (-R) then absLog x else 0

def logTail (R x : ℝ) : ℝ≥0∞ :=
  if ENNReal.ofReal R < absLog x then absLog x else 0

/-- The large-log part is bounded using the second moment. -/
theorem tail_pointwise {R : ℝ} (hR : 0 < R) (x : ℝ) :
    logTail R x ≤ smallLog R x + ENNReal.ofReal (Real.exp (-R) * power 1 x) := by
  unfold logTail smallLog
  by_cases hsmall : x < Real.exp (-R)
  · rw [if_pos hsmall]
    split
    · exact le_self_add
    · exact zero_le
  rw [if_neg hsmall, zero_add]
  have hx : 0 < x := (Real.exp_pos _).trans_le (not_lt.mp hsmall)
  rw [absLog, if_neg hx.ne']
  split
  next h =>
    have hlarge := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le).mp h
    have hlog : R < Real.log x := by
      rcases lt_abs.mp hlarge with hpos | hneg
      · exact hpos
      · exact (hsmall ((Real.log_lt_iff_lt_exp hx).mp (by linarith))).elim
    rw [abs_of_pos (hR.trans hlog)]
    apply ENNReal.ofReal_le_ofReal
    have hxl := (Real.lt_log_iff_exp_lt hx).mp hlog
    have h1 : 1 ≤ Real.exp (-R) * x := by
      rw [Real.exp_neg, inv_mul_eq_div]
      exact (one_le_div (Real.exp_pos R)).mpr hxl.le
    calc
      Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
      _ ≤ Real.exp (-R) * x * x := by simpa using mul_le_mul_of_nonneg_right h1 hx.le
      _ = Real.exp (-R) * power 1 x := by unfold power; ring
  next => exact zero_le

theorem log_tail_integral {R : ℝ} (hR : 0 < R) (h2 : Integrable (power 1) μ) :
    (∫⁻ x, logTail R x ∂μ) ≤ (∫⁻ x, smallLog R x ∂μ) +
      ENNReal.ofReal (Real.exp (-R) * ∫ x, power 1 x ∂μ) := by
  have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (-R) * power 1 x)) :=
    (show Continuous (fun x => Real.exp (-R) * power 1 x) by
      unfold power; fun_prop).measurable.ennreal_ofReal
  apply (lintegral_mono (μ := μ) (tail_pointwise hR)).trans
  rw [lintegral_add_right _ hmeas, ← integral_const_mul]
  rw [ofReal_integral_eq_lintegral_ofReal (h2.const_mul (Real.exp (-R)))
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (power_nonneg _ x))]

omit [∀ n ω, IsProbabilityMeasure (ν n ω)] in
/-- Uniform Markov bound at threshold δ, using the expected second moment.
Choosing δ = ε/2 and C = 2(d + |z|²) gives the constant in the paper. -/
theorem log_tail_probability {C R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (n : ℕ) (h2 : FiniteMoment P ν 1) (hC : Expected P ν 1 n ≤ C) :
    P {ω | ENNReal.ofReal (δ+δ) < ∫⁻ x, logTail R x ∂(ν n ω)} ≤
      P {ω | ENNReal.ofReal δ < ∫⁻ x, smallLog R x ∂(ν n ω)} +
        ENNReal.ofReal (Real.exp (-R) * C / δ) := by
  let X (ω : Ω) := Real.exp (-R) * ∫ x, power 1 x ∂(ν n ω)
  have hnn : 0 ≤ᵐ[P] X := Eventually.of_forall fun _ =>
    mul_nonneg (Real.exp_pos _).le (integral_nonneg (power_nonneg _))
  have hMarkov : P {ω | δ ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-R) * C / δ) := by
    have h := mul_meas_ge_le_integral_of_nonneg hnn ((h2.2 n).const_mul _) δ
    have hx : (∫ ω, X ω ∂P) ≤ Real.exp (-R) * C := by
      unfold X
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
    have hm : P.real {ω | δ ≤ X ω} ≤ Real.exp (-R) * C / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      exact h.trans hx
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      using ENNReal.ofReal_le_ofReal hm
  apply le_trans _ (add_le_add le_rfl hMarkov)
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  change ENNReal.ofReal δ < (∫⁻ x, smallLog R x ∂(ν n ω)) ∨ δ ≤ X ω
  change ENNReal.ofReal (δ+δ) < (∫⁻ x, logTail R x ∂(ν n ω)) at hω
  rw [ENNReal.ofReal_add hδ.le hδ.le] at hω
  by_contra! hb
  exact (not_le.mpr hω) ((log_tail_integral hR (h2.1 n ω)).trans
    (add_le_add hb.1 (ENNReal.ofReal_le_ofReal hb.2.le)))

/-- The cited lower-tail hypothesis, at one fixed shift z. -/
def SmallLogInput (P : Measure Ω) (ν : ℕ → Ω → Measure ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun R : ℝ => limsup (fun n : ℕ =>
      P {ω | ENNReal.ofReal δ < ∫⁻ x, smallLog R x ∂(ν n ω)}) atTop)
      atTop (𝓝 0)

omit [∀ n ω, IsProbabilityMeasure (ν n ω)] in
/-- Both tails, in the order of limits of the Hermitization argument. -/
theorem log_uniform_integrability {C : ℝ} (h2 : FiniteMoment P ν 1)
    (hC : ∀ n, Expected P ν 1 n ≤ C) (hsmall : SmallLogInput P ν)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun R : ℝ => limsup (fun n : ℕ =>
      P {ω | ENNReal.ofReal ε < ∫⁻ x, logTail R x ∂(ν n ω)}) atTop)
      atTop (𝓝 0) := by
  let δ := ε/2
  let bound (R : ℝ) := ENNReal.ofReal (Real.exp (-R) * C / δ)
  have hδ : 0 < δ := half_pos hε
  have hlim : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C).div_const δ)
  have ht := (hsmall δ hδ).add hlim
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  let q (n : ℕ) := P {ω | ENNReal.ofReal δ < ∫⁻ x, smallLog R x ∂(ν n ω)}
  have heq : ε = δ + δ := (add_halves ε).symm
  change _ ≤ limsup q atTop + bound R
  have hadd : limsup (fun n => q n + bound R) atTop ≤ limsup q atTop + bound R := by
    rw [Filter.limsup_eq, Filter.limsup_eq, ENNReal.sInf_add]
    exact le_iInf₂ fun b hb => sInf_le (hb.mono fun n hn => add_le_add_left hn (bound R))
  refine le_trans ?_ hadd
  refine limsup_le_limsup ?_
  filter_upwards with n
  rw [heq]
  exact log_tail_probability hR hδ n h2 (hC n)

/-! ## The arithmetic of the pattern expansion -/

/-- Poisson factorial moment, including the term r = 0. -/
theorem poisson_factorial (d : ℝ) (r : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial r : ℝ) *
      (Real.exp (-d) * d^n / (n.factorial : ℝ))) (d^r) := by
  let f (n : ℕ) := (n.descFactorial r : ℝ) *
      (Real.exp (-d) * d^n / (n.factorial : ℝ))
  have hzero : ∑ n ∈ Finset.range r, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
  have hs := (NormedSpace.expSeries_div_hasSum_exp d).mul_left (d^r * Real.exp (-d))
  rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hs
  have hshift : HasSum (fun n => f (n+r)) (d^r) := by
    apply hs.congr_fun
    intro n
    have heq : (n.factorial : ℝ) * ((n+r).descFactorial r : ℝ) = ((n+r).factorial : ℝ) := by
      have hh := Nat.factorial_mul_descFactorial (Nat.le_add_left r n)
      rw [Nat.add_sub_cancel] at hh
      exact_mod_cast hh
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hnr : ((n+r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n+r)).ne'
    dsimp [f]
    rw [pow_add]
    field_simp
    rw [← heq]
    ring
  have h := (hasSum_nat_add_iff (f := f) r).mp hshift
  rw [hzero, add_zero] at h
  exact h

/-- Normalized number of injective labelings of v distinct vertices. -/
theorem injective_ratio (v : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial v : ℝ) / (n : ℝ)^v) atTop (𝓝 1) := by
  induction v with
  | zero => simp [tendsto_const_nhds]
  | succ v ih =>
    have hv : Tendsto (fun n : ℕ => (v : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hv).mul ih
    rw [sub_zero, one_mul] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop v] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le v) hn).ne'
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn.le, pow_succ,
      show 1 - (v : ℝ) / n = ((n : ℝ) - v) / n by rw [sub_div, div_self hn'],
      div_mul_div_comm, mul_comm (n : ℝ) ((n : ℝ)^v)]

/-- Scalar multiplier of cπ(z) d^(eπ) after including the 1/n normalization. -/
def labelingWeight (v e n : ℕ) : ℝ :=
  (n.descFactorial v : ℝ) / (n : ℝ)^(e+1)

theorem labeling_bound {v e n : ℕ} (hv : v ≤ e+1) (hn : 0 < n) :
    0 ≤ labelingWeight v e n ∧ labelingWeight v e n ≤ 1 := by
  unfold labelingWeight
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact le_trans (show (n.descFactorial v : ℝ) ≤ (n : ℝ)^v by
    exact_mod_cast Nat.descFactorial_le_pow n v) (pow_le_pow_right₀ hn' hv)

theorem labeling_limit {v e : ℕ} (hv : v ≤ e+1) :
    Tendsto (labelingWeight v e) atTop (𝓝 (if v = e+1 then 1 else 0)) := by
  rcases hv.eq_or_lt with he | hh
  · rw [if_pos he, he]
    exact injective_ratio _
  rw [if_neg hh.ne]
  have hp : e+1-v ≠ 0 := by omega
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)^(e+1-v)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hp).comp tendsto_natCast_atTop_atTop)
  have ht := (injective_ratio v).mul hz
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  unfold labelingWeight
  rw [div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hh.le]

/-- Once the finite pattern expansion is supplied, exactly the patterns
with v = e+1 survive. The complex weights w include the scalar factors
and d^e; no positivity of individual terms is needed. -/
theorem tree_pattern_limit {ι : Type*} (s : Finset ι) (v e : ι → ℕ) (w : ι → ℂ)
    (h : ∀ i ∈ s, v i ≤ e i + 1) :
    Tendsto (fun n => ∑ i ∈ s, w i * (labelingWeight (v i) (e i) n : ℂ))
      atTop (𝓝 (∑ i ∈ s.filter (fun i => v i = e i + 1), w i)) := by
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro i hi
  have hlim := (tendsto_ofReal_iff.mpr (labeling_limit (h i hi))).const_mul (w i)
  by_cases he : v i = e i + 1
  · simpa [he] using hlim
  · simpa [he] using hlim

theorem tree_pattern_bound {ι : Type*} (s : Finset ι) (v e : ι → ℕ) (w : ι → ℂ)
    (h : ∀ i ∈ s, v i ≤ e i + 1) {n : ℕ} (hn : 0 < n) :
    ‖∑ i ∈ s, w i * (labelingWeight (v i) (e i) n : ℂ)‖ ≤ ∑ i ∈ s, ‖w i‖ := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨ha, hb⟩ := labeling_bound (h i hi) hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  exact mul_le_of_le_one_right (norm_nonneg _) hb

end
end SpectralEdge.Truncation
