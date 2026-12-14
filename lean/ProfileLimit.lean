module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-!
## Recovering a differentiable profile from its slope and one anchor

Only the values at the origin need to converge separately. A common
Lipschitz bound on the derivatives gives an integrable majorant on
every compact interval and continuity of the pointwise limiting slope.
-/

@[expose] public section

namespace SpectralEdge.ProfileLimit
open MeasureTheory Filter Topology
noncomputable section

def primitive (A : ℝ) (G : ℝ → ℝ) (x : ℝ) := A + ∫ y in (0:ℝ)..x, G y

variable {f g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {K A : ℝ}

private lemma slope_cont {u : ℝ → ℝ}
    (hl : ∀ x y, |u x - u y| ≤ K * |x-y|) : Continuous u := by
  have h : LipschitzWith (Real.toNNReal K) u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (hl x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))
  exact h.continuous

theorem slope_limit (hl : ∀ n x y, |g n x - g n y| ≤ K * |x-y|)
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    ∀ x y, |G x - G y| ≤ K * |x-y| :=
  fun x y => le_of_tendsto ((hg x).sub (hg y)).abs
    (Eventually.of_forall fun n => hl n x y)

/-- Integrate the limiting slope over the oriented interval from 0 to x. -/
theorem primitive_tendsto (hd : ∀ n x, HasDerivAt (f n) (g n x) x)
    (hl : ∀ n x y, |g n x - g n y| ≤ K * |x-y|)
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (h₀ : Tendsto (fun n => f n 0) atTop (𝓝 A)) (x : ℝ) :
    Tendsto (fun n => f n x) atTop (𝓝 (primitive A G x)) := by
  have hc (n) := slope_cont (hl n)
  let M (y : ℝ) := K * |y| + (|G 0| + 1)
  have hm : Continuous M := (continuous_const.mul continuous_id.abs).add continuous_const
  have hi : Tendsto (fun n => ∫ y in (0:ℝ)..x, g n y) atTop (𝓝 (∫ y in (0:ℝ)..x, G y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence M
      (Eventually.of_forall fun n => (hc n).aestronglyMeasurable) ?_
      (hm.intervalIntegrable _ _) (Eventually.of_forall fun y _ => hg y)
    filter_upwards [(hg 0).abs.eventually_lt_const (lt_add_one _)] with n hn
    refine Eventually.of_forall fun y _ => ?_
    rw [Real.norm_eq_abs]
    have h := hl n y 0
    rw [sub_zero] at h
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans
      (add_le_add le_rfl hn.le)
  refine (h₀.add hi).congr' (Eventually.of_forall fun n => ?_)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd n y)
    ((hc n).intervalIntegrable _ _)]
  ring

theorem primitive_deriv (A : ℝ) (hl : ∀ n x y, |g n x - g n y| ≤ K * |x-y|)
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x))) (x : ℝ) :
    HasDerivAt (primitive A G) (G x) x := by
  have hc := slope_cont (slope_limit hl hg)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add A

theorem transfer (hd : ∀ n x, HasDerivAt (f n) (g n x) x)
    (hl : ∀ n x y, |g n x - g n y| ≤ K * |x-y|)
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (h₀ : Tendsto (fun n => f n 0) atTop (𝓝 A)) :
    ∃ F : ℝ → ℝ, (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) ∧
      ∀ x, HasDerivAt F (G x) x :=
  ⟨primitive A G, primitive_tendsto hd hl hg h₀, primitive_deriv A hl hg⟩

end
end SpectralEdge.ProfileLimit
