module

public import LogLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Local logarithmic singularities in the complex plane

Floor the logarithm at -R. For any location w, the total L¹ error in
the shift variable z is bounded by a geometric sum of the areas of
balls centered at w. No assumption is made about how w is sampled.
-/

@[expose] public section

namespace SpectralEdge.LogKernel
open MeasureTheory Filter Metric
open scoped Topology ENNReal
noncomputable section

variable {R : ℝ} {z w : ℂ}

def kernel (z w : ℂ) := Real.log ‖z-w‖

def floored (R : ℝ) (z w : ℂ) := Real.log (max (Real.exp (-R)) ‖z-w‖)

def loss (R : ℝ) (z w : ℂ) := |floored R z w - kernel z w|

theorem floor_continuous (R : ℝ) :
    Continuous (fun p : ℂ × ℂ => floored R p.1 p.2) := by
  apply Continuous.log
  · fun_prop
  · intro p
    exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'

theorem kernel_meas : Measurable (fun p : ℂ × ℂ => kernel p.1 p.2) :=
  Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm

theorem loss_meas (R : ℝ) : Measurable (fun p : ℂ × ℂ => loss R p.1 p.2) :=
  continuous_abs.measurable.comp ((floor_continuous R).measurable.sub kernel_meas)

/-- The k-th unit of lost logarithm occurs only in the k-th small ball. -/
private theorem loss_ball {k : ℕ} (h : (k:ℝ) < loss R z w) :
    z ∈ ball w (Real.exp (-R-k)) := by
  rw [mem_ball, dist_eq_norm]
  by_cases he : z = w
  · simpa [he] using Real.exp_pos (-R-(k:ℝ))
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hlt : ‖z-w‖ < Real.exp (-R) := by
    by_contra! hn
    simp [loss, floored, kernel, max_eq_right hn] at h
    exact (not_lt.mpr (Nat.cast_nonneg _)) h
  have hlog := (Real.log_lt_iff_lt_exp hpos).mpr hlt
  rw [loss, floored, kernel, max_eq_left hlt.le, Real.log_exp,
    abs_of_pos (sub_pos.mpr hlog)] at h
  exact (Real.log_lt_iff_lt_exp hpos).mp (by linarith)

theorem loss_series (R : ℝ) (z w : ℂ) :
    ENNReal.ofReal (loss R z w) ≤
      ∑' k : ℕ, (ball w (Real.exp (-R-k))).indicator (fun _ => (1:ℝ≥0∞)) z := by
  let m := ⌈loss R z w⌉₊
  have hm : loss R z w ≤ (m : ℝ) := Nat.le_ceil _
  apply le_trans (ENNReal.ofReal_le_ofReal hm)
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range m))
  have he (k : ℕ) (hk : k ∈ Finset.range m) :
      (ball w (Real.exp (-R-k))).indicator (fun _ => (1:ℝ≥0∞)) z = 1 :=
    Set.indicator_of_mem (loss_ball (Nat.lt_ceil.mp (Finset.mem_range.mp hk))) _
  rw [Finset.sum_congr rfl he]
  simp

def cost (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-R)^2) *
    ((1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ * volume (ball (0:ℂ) 1))

private theorem area_term (R : ℝ) (w : ℂ) (k : ℕ) :
    volume (ball w (Real.exp (-R-k))) =
      ENNReal.ofReal (Real.exp (-R)^2) *
      (ENNReal.ofReal (Real.exp (-2)) ^ k * volume (ball (0:ℂ) 1)) := by
  rw [Measure.addHaar_ball_of_pos _ _ (Real.exp_pos _), Module.finrank_eq_card_basis Complex.basisOneI,
    Fintype.card_fin]
  have he : Real.exp (-R-k)^2 = Real.exp (-R)^2 * Real.exp (-2)^k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [ENNReal.ofReal_pow (Real.exp_pos (-2)).le]

theorem cost_finite (R : ℝ) : cost R < ∞ := by
  have ht : ENNReal.ofReal (Real.exp (-2)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt ht).ne')) measure_ball_lt_top)

theorem cost_tends_zero : Tendsto cost atTop (𝓝 0) := by
  let c := (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ * volume (ball (0:ℂ) 1)
  have hc : c ≠ ∞ := by
    simpa [c, cost] using (cost_finite 0).ne
  have he : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.exp (-R)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2)
  have h1 : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.exp (-R)^2) * c) atTop (𝓝 (0 * c)) :=
    ENNReal.Tendsto.mul_const (b := c) he (Or.inr hc)
  rw [zero_mul] at h1
  exact h1

/-- The L¹ cost is exponentially small, uniformly in the location w. -/
theorem loss_bound (R : ℝ) (w : ℂ) :
    (∫⁻ z, ENNReal.ofReal (loss R z w)) ≤ cost R := by
  apply (lintegral_mono (μ := volume) (fun z => loss_series R z w)).trans
  rw [lintegral_tsum (fun _ => (measurable_const.indicator measurableSet_ball).aemeasurable)]
  simp_rw [show (fun _ : ℂ => (1:ℝ≥0∞)) = 1 from rfl,
    lintegral_indicator_one measurableSet_ball, area_term]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  exact le_rfl

theorem kernel_locally_integrable (w : ℂ) :
    LocallyIntegrable (fun z => kernel z w) volume := by
  have hf : Continuous (fun z => floored 0 z w) := by
    apply Continuous.log
    · fun_prop
    · intro z
      exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'
  have hg : Measurable (fun z => kernel z w) := by
    unfold kernel
    fun_prop
  have hi : Integrable (fun z => floored 0 z w - kernel z w) volume := by
    refine ⟨(hf.measurable.sub hg).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact (loss_bound 0 w).trans_lt (cost_finite 0)
  have h := (hf.locallyIntegrable (μ := volume)).sub hi.locallyIntegrable
  simpa [Pi.sub_def] using h

def meanLoss (R : ℝ) (μ : Measure ℂ) (z : ℂ) :=
  ∫⁻ w, ENNReal.ofReal (loss R z w) ∂μ

theorem meanLoss_meas (R : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measurable (meanLoss R μ) :=
  (loss_meas R).ennreal_ofReal.lintegral_prod_right'

theorem meanLoss_bound (R : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (∫⁻ z, meanLoss R μ z) ≤ cost R := by
  unfold meanLoss
  rw [lintegral_lintegral_swap (loss_meas R).ennreal_ofReal.aemeasurable]
  exact (lintegral_mono (μ := μ) (loss_bound R)).trans (by simp)

theorem meanLoss_finite (R : ℝ) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂volume, meanLoss R μ z < ∞ :=
  ae_lt_top (meanLoss_meas R μ) ((meanLoss_bound R μ).trans_lt (cost_finite R)).ne

end
end SpectralEdge.LogKernel
