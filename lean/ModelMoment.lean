module

public import Bernoulli
public import Hermitization
public import Truncation

/-!
# Second moment of the empirical singular law for the shifted matrix

The sum of squared singular values is the trace of the Gram matrix.
In the Bernoulli model we compute the expectation entry by entry,
including the diagonal entries. The bound is valid for all dimensions,
also when the Bernoulli parameter is clipped at 1.
-/

@[expose] public section

namespace SpectralEdge.ModelMoment
open Matrix Polynomial MeasureTheory Filter Hermitization Bernoulli
open scoped Topology ENNReal
noncomputable section

variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

private theorem spectrum_trace (M : Sq) :
    ∑ i, Eigenlists.spectrum M i = M.trace := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp [Matrix.trace]
  | inr h =>
    have he := (IsAlgClosed.splits M.charpoly).nextCoeff_eq_neg_sum_roots_of_monic M.charpoly_monic
    rw [nextCoeff, charpoly_natDegree_eq_dim, if_neg (Fintype.card_ne_zero :
        Fintype.card (Fin n) ≠ 0), ← Eigenlists.spectrum_roots, Multiset.sum_coe,
        List.sum_ofFn] at he
    rw [trace_eq_neg_charpoly_coeff, he, neg_neg]

/-- Squared Hilbert-Schmidt norm, summed by columns. -/
def hs2 (M : Sq) := ∑ i, ∑ j, ‖M j i‖ ^ 2

theorem singular_sum (M : Sq) :
    (∑ i, singular M i ^ 2) = hs2 M := by
  have he (i : Fin n) :
      ((singular M i ^ 2 : ℝ) : ℂ) = Eigenlists.spectrum (Mᴴ * M) i := by
    obtain ⟨t, ht, ht'⟩ := gram_root M i
    rw [singular, ht', Complex.ofReal_re, Real.sq_sqrt ht]
  apply Complex.ofReal_injective
  simp_rw [hs2, Complex.ofReal_sum, he]
  rw [spectrum_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem hs2_sub (M N : Sq) : hs2 (M-N) ≤ 2 * (hs2 M + hs2 N) := by
  unfold hs2
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (M j i) (N j i)) 2
  nlinarith [sq_nonneg (‖M j i‖-‖N j i‖)]

theorem hs2_scalar (z : ℂ) : hs2 (z • (1 : Sq)) = n * ‖z‖ ^ 2 := by
  simp [hs2, Matrix.one_apply, apply_ite, ite_mul, mul_ite]

theorem entry_moment (d : ℝ) (i j : Fin n) :
    (∫ ω, ‖matrix ω i j‖ ^ 2 ∂law d n) = prob d n := by
  let E := {ω : Ω n | matrix ω i j = 1}
  have he (ω : Ω n) : ‖matrix ω i j‖ ^ 2 = E.indicator 1 ω := by
    by_cases h : ω (i,j) = true <;> simp [E, matrix, h, Set.indicator]
  simp_rw [he]
  rw [integral_indicator_one (Set.to_countable _).measurableSet, Measure.real,
    entry_one, ENNReal.toReal_ofReal (prob_nonneg d n)]

theorem hs2_expectation (d : ℝ) (n : ℕ) :
    (∫ ω, hs2 (matrix ω) ∂law d n) = (n : ℝ) * (n * prob d n) := by
  unfold hs2
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), entry_moment]
  simp

theorem hs2_unclipped {d : ℝ} (hd : 0 ≤ d) (hn : d ≤ n) (hn' : 0 < n) :
    (∫ ω, hs2 (matrix ω) ∂law d n) = (n : ℝ) * d := by
  rw [hs2_expectation, prob_eq hd hn hn', mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem n_prob {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : (n : ℝ) * prob d n ≤ d := by
  by_cases hn : n = 0
  · simpa [hn] using hd
  have hp : 0 < (n:ℝ) := by positivity
  have hb : prob d n ≤ d / n := max_le (by positivity) (min_le_right _ _)
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp hb

def shifted (z : ℂ) (ω : Ω n) : Sq := matrix ω - z • (1 : Sq)

/-- The empirical singular law. At size zero take the zero measure;
at every positive size the mass is one. -/
def ν (z : ℂ) (ω : Ω n) : Measure ℝ :=
  ENNReal.ofReal (1 / (n:ℝ)) • ∑ i, Measure.dirac (singular (shifted z ω) i)

theorem integrable_ν (z : ℂ) (ω : Ω n) (f : ℝ → ℝ) : Integrable f (ν z ω) :=
  (integrable_finsetSum_measure.mpr (fun _ _ => integrable_dirac (by simp))).smul_measure
    ENNReal.ofReal_ne_top

theorem integral_ν (z : ℂ) (ω : Ω n) (f : ℝ → ℝ) :
    (∫ t, f t ∂ν z ω) = (∑ i, f (singular (shifted z ω) i)) / n := by
  rw [ν, integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div, inv_mul_eq_div]
  simp

theorem probability_ν (hn : 0 < n) (z : ℂ) (ω : Ω n) : IsProbabilityMeasure (ν z ω) := by
  have h : (ν z ω).real Set.univ = 1 := by
    simpa [div_self (by positivity : (n:ℝ) ≠ 0)] using integral_ν z ω (fun _ => 1)
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp h

theorem second_moment (z : ℂ) (ω : Ω n) :
    (∫ t, t^2 ∂ν z ω) = hs2 (shifted z ω) / n := by
  rw [integral_ν, singular_sum]

/-- The second-moment estimate in Step 2, on the actual product law. -/
theorem second_moment_bound {d : ℝ} (hd : 0 ≤ d) (z : ℂ) (n : ℕ) :
    (∫ ω, ∫ t, t^2 ∂ν z ω ∂law d n) ≤ 2 * (d + ‖z‖^2) := by
  simp_rw [second_moment]
  rw [integral_div]
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero]
    positivity
  have hp : 0 < (n:ℝ) := by positivity
  rw [div_le_iff₀ hp]
  have h (ω : Ω n) : hs2 (shifted z ω) ≤ 2 * (hs2 (matrix ω) + n * ‖z‖^2) := by
    rw [← hs2_scalar]
    exact hs2_sub _ _
  apply (integral_mono Integrable.of_finite Integrable.of_finite h).trans
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    hs2_expectation, integral_const, probReal_univ, one_smul]
  linarith only [mul_le_mul_of_nonneg_left (n_prob hd n) hp.le]

/-! ## Upper logarithmic tail and the remaining lower-tail input -/

open Truncation

def upperLog (R z' : ℝ) : ℝ := if Real.exp R < z' then Real.log z' else 0

private theorem upperLog_bounds {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 ≤ upperLog R t ∧ upperLog R t ≤ Real.exp (-R) * t^2 := by
  unfold upperLog
  split
  next h =>
    have ht := (Real.exp_pos _).trans h
    have hlog := hR.trans ((Real.lt_log_iff_exp_lt ht).mpr h)
    have hfac : 1 ≤ Real.exp (-R) * t := by
      rw [Real.exp_neg, inv_mul_eq_div]
      exact (one_le_div (Real.exp_pos R)).mpr h.le
    refine ⟨hlog.le, ?_⟩
    calc
      Real.log t ≤ t := by linarith only [Real.log_le_sub_one_of_pos ht]
      _ ≤ Real.exp (-R) * t * t := by simpa using mul_le_mul_of_nonneg_right hfac ht.le
      _ = Real.exp (-R) * t^2 := by ring
  next => exact ⟨le_rfl, by positivity⟩

/-- The expected upper logarithmic tail. This estimate needs no lower-tail
or convergence assumption. -/
theorem expected_upper_log {d R : ℝ} (hd : 0 ≤ d) (hR : 0 < R) (z : ℂ) (n : ℕ) :
    (∫ ω, ∫ t, upperLog R t ∂ν z ω ∂law d n) ≤
      2 * Real.exp (-R) * (d + ‖z‖^2) := by
  have h (ω : Ω n) : (∫ t, upperLog R t ∂ν z ω) ≤
      Real.exp (-R) * (∫ t, t^2 ∂ν z ω) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_ν z ω _) (integrable_ν z ω _)
      (fun t => (upperLog_bounds hR t).2)
  apply (integral_mono Integrable.of_finite Integrable.of_finite h).trans
  rw [integral_const_mul, mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (second_moment_bound hd z n) (Real.exp_pos _).le

/-- Markov's bound with the paper's threshold ε/2 and explicit constant 4. -/
theorem upper_log_probability {d R ε : ℝ} (hd : 0 ≤ d) (hR : 0 < R)
    (hε : 0 < ε) (z : ℂ) (n : ℕ) :
    law d n {ω | ε/2 < ∫ t, upperLog R t ∂ν z ω} ≤
      ENNReal.ofReal (4 * Real.exp (-R) * (d + ‖z‖^2) / ε) := by
  let X (ω : Ω n) := ∫ t, upperLog R t ∂ν z ω
  have hn : 0 ≤ᵐ[law d n] X :=
    Eventually.of_forall fun _ => integral_nonneg (fun t => (upperLog_bounds hR t).1)
  have hm := (mul_meas_ge_le_integral_of_nonneg hn Integrable.of_finite (ε/2)).trans
    (expected_upper_log hd hR z n)
  have h : (law d n).real {ω | ε/2 ≤ X ω} ≤ 4 * Real.exp (-R) * (d + ‖z‖^2) / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hm]
  apply le_trans (measure_mono (μ := law d n)
    (show {ω | ε/2 < X ω} ⊆ {ω | ε/2 ≤ X ω} from fun ω ha => (show ε/2 < X ω from ha).le))
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal h

/-- The lower singular-value tail input at one fixed shift. The
integrand uses +∞ at zero and keeps precisely t < exp(-R). -/
def SmallLog (d : ℝ) (z : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun R : ℝ => limsup (fun n : ℕ =>
      law d n {ω | ENNReal.ofReal δ < ∫⁻ t, smallLog R t ∂ν z ω}) atTop)
      atTop (𝓝 0)

private theorem both_tails {d R δ : ℝ} (hd : 0 ≤ d) (hR : 0 < R)
    (hδ : 0 < δ) (z : ℂ) (n : ℕ) :
    law d n {ω | ENNReal.ofReal (δ+δ) < ∫⁻ t, logTail R t ∂ν z ω} ≤
      law d n {ω | ENNReal.ofReal δ < ∫⁻ t, smallLog R t ∂ν z ω} +
        ENNReal.ofReal (Real.exp (-R) * (2 * (d + ‖z‖^2)) / δ) := by
  have h2 : FiniteMoment (law d n) (fun _ => ν z) 1 :=
    ⟨fun _ ω => integrable_ν z ω _, fun _ => Integrable.of_finite⟩
  apply log_tail_probability hR hδ n h2
  simpa only [Expected, power, pow_one] using second_moment_bound hd z n

/-- Step 2 for the varying Bernoulli spaces: only the external small
singular-value estimate remains as an input. No common coupling is used. -/
theorem log_uniform_integrability {d : ℝ} {z : ℂ}
    (hd : 0 ≤ d) (hsmall : SmallLog d z) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun R : ℝ => limsup (fun n : ℕ =>
      law d n {ω | ENNReal.ofReal ε < ∫⁻ t, logTail R t ∂ν z ω}) atTop)
      atTop (𝓝 0) := by
  let δ := ε/2
  let C := 2 * (d + ‖z‖^2)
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
  let q (n : ℕ) := law d n {ω | ENNReal.ofReal δ < ∫⁻ t, smallLog R t ∂ν z ω}
  have heq : ε = δ + δ := (add_halves ε).symm
  change _ ≤ limsup q atTop + bound R
  have hadd : limsup (fun n => q n + bound R) atTop ≤ limsup q atTop + bound R := by
    rw [Filter.limsup_eq, Filter.limsup_eq, ENNReal.sInf_add]
    exact le_iInf₂ fun b hb => sInf_le (hb.mono fun n hn => add_le_add_left hn (bound R))
  refine le_trans ?_ hadd
  refine limsup_le_limsup ?_
  filter_upwards with n
  rw [heq]
  exact both_tails hd hR hδ z n

end
end SpectralEdge.ModelMoment
