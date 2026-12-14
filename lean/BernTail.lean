module

public import BernPoly
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
## Uniform approximation by finitely many coefficients

The approximation holds *simultaneously* on a closed disk strictly
inside the reciprocal spectral circle, uniformly over the matrix size.
-/

@[expose] public section

namespace SpectralEdge.RandomCharpoly
open MeasureTheory Bernoulli Finset Polynomial Filter Topology
open scoped ENNReal
noncomputable section

variable {n : ℕ} {d r ε : ℝ}

/-- A first moment estimate with the same exponential rate as the L² estimate. -/
theorem coefficient_norm (hd : 0 < d) (n k : ℕ) :
    (∫ ω, ‖(matrix ω).charpolyRev.coeff k‖ ∂law d n) ≤
      (1 + (k:ℝ)*d) * (Real.sqrt d)^k := by
  let b := (Real.sqrt d)^k
  have hb : 0 < b := pow_pos (Real.sqrt_pos.mpr hd) _
  have hb2 : b^2 = d^k := by
    rw [show b = (Real.sqrt d)^k from rfl, ← pow_mul, Nat.mul_comm, pow_mul,
      Real.sq_sqrt hd.le]
  have hs (ω : Ω n) : (2*b)*‖(matrix ω).charpolyRev.coeff k‖ ≤
      ‖(matrix ω).charpolyRev.coeff k‖^2 + d^k := by
    rw [← hb2]
    nlinarith [sq_nonneg (‖(matrix ω).charpolyRev.coeff k‖ - b)]
  have hint := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite hs
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  refine le_trans hint (le_trans (add_le_add_left (coefficient_sq hd.le n k) _) ?_)
  change (1 + (k:ℝ)*d) * d^k + d^k ≤ 2*b*((1+(k:ℝ)*d)*b)
  rw [← hb2]
  nlinarith [show 0 ≤ (k:ℝ)*d*b^2 by positivity]

def low (m : ℕ) (ω : Ω n) (z : ℂ) :=
  ∑ k ∈ range m, (matrix ω).charpolyRev.coeff k * z^k

def overhead (r : ℝ) (m : ℕ) (ω : Ω n) :=
  ∑ k ∈ range (n+1), ‖(matrix ω).charpolyRev.coeff (m+k)‖ * r^(m+k)

theorem error_le (m : ℕ) (ω : Ω n) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(matrix ω).charpolyRev.eval z - low m ω z‖ ≤ overhead r m ω := by
  have hdeg : (matrix ω).charpolyRev.natDegree < m+(n+1) := by
    rw [← Matrix.reverse_charpoly]
    refine lt_of_le_of_lt (reverse_natDegree_le _) ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  rw [eval_eq_sum_range' hdeg, sum_range_add, low, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro k _
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

def envelope (d r : ℝ) (k : ℕ) : ℝ := (1 + (k:ℝ)*d) * (Real.sqrt d*r)^k

theorem envelope_summable (hr : 0 ≤ r) (hs : Real.sqrt d*r < 1) :
    Summable (envelope d r) := by
  have h : ‖Real.sqrt d*r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hs
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h0 := summable_geometric_of_lt_one (show 0 ≤ Real.sqrt d*r by positivity) hs
  refine (h0.add (h1.mul_left d)).congr ?_
  intro k
  simp only [envelope,Pi.add_apply,pow_one]
  ring

theorem expected_overhead (hd : 0 < d) (hr : 0 ≤ r) (hs : Real.sqrt d*r < 1)
    (m n : ℕ) :
    (∫ ω, overhead r m ω ∂law d n) ≤ ∑' k, envelope d r (k+m) := by
  unfold overhead
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hsum := (summable_nat_add_iff m).mpr (envelope_summable hr hs)
  refine le_trans ?_ (hsum.sum_le_tsum (range (n+1)) (fun k _ => by
    dsimp [envelope]; positivity))
  apply sum_le_sum
  intro k _
  rw [integral_mul_const, envelope,Nat.add_comm k m, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coefficient_norm hd n _) (pow_nonneg hr _)

def badTail (r ε : ℝ) (m n : ℕ) : Set (Ω n) :=
  {ω | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε ≤ ‖(matrix ω).charpolyRev.eval z - low m ω z‖}

theorem badTail_probability (hd : 0 < d) (hr : 0 ≤ r) (hs : Real.sqrt d*r < 1)
    (hε : 0 < ε) (m n : ℕ) :
    law d n (badTail r ε m n) ≤ ENNReal.ofReal ((∑' k, envelope d r (k+m)) / ε) := by
  have hn : 0 ≤ᵐ[law d n] (overhead r m) :=
    Eventually.of_forall fun _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have h := (mul_meas_ge_le_integral_of_nonneg hn Integrable.of_finite ε).trans
    (expected_overhead hd hr hs m n)
  have hh : (law d n).real {ω | ε ≤ overhead r m ω} ≤ (∑' k, envelope d r (k+m)) / ε := by
    rw [le_div_iff₀ hε,mul_comm]
    exact h
  apply le_trans _ (show law d n {ω | ε ≤ overhead r m ω} ≤ _ from by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using ENNReal.ofReal_le_ofReal hh)
  apply measure_mono
  rintro ω ⟨z,hz,he⟩
  exact he.trans (error_le m ω hz)

/-- For every fixed ε > 0, and every closed disk of radius r < 1/√d,
the probability of error ≥ ε somewhere on that disk tends to zero
uniformly in n as the number m of retained terms increases. -/
theorem uniform_approximation (hd : 0 < d) (hr : 0 ≤ r) (hs : Real.sqrt d*r < 1)
    (hε : 0 < ε) :
    Tendsto (fun m => ⨆ n, law d n (badTail r ε m n)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal ((tendsto_sum_nat_add (envelope d r)).div_const ε)
  rw [zero_div,ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun m => iSup_le (badTail_probability hd hr hs hε m))

end
end SpectralEdge.RandomCharpoly
