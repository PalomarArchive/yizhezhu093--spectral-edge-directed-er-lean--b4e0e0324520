module

public import TreeRadial

/-!
## Strict radial monotonicity at fixed regularization

Both branch sums are at least η, so the mean pair weight is strictly
less than one. At a fixed regularization there is no need for a uniform
moment estimate: the gain inequality can use the actual half-moment.
-/

@[expose] public section

namespace SpectralEdge.TreeSpace
open MeasureTheory Filter Topology

variable {d η r u : ℝ}

/-- A deterministic upper bound on the regularized pair weight. -/
theorem regular_le (hd : 1 < d) (he : 0 < η) (hr : 0 < r) :
    regular d r η ≤ r^2 / (r^2 + η^2) := by
  let A := star hd hr hr he
  have hm : (∫ ω, A.val false ω ∂A.P) = regular d r η := pair_mean hd hr hr he false
  have hb (ω : A.Ω) : A.val false ω ≤ r^2 / (r^2 + η^2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
    apply add_le_add le_rfl
    rw [sq η]
    exact mul_le_mul (A.lowerU false ω) (A.lower false ω) he.le
      (he.le.trans (A.lowerU false ω))
  rw [← hm]
  refine (integral_mono (A.intVal false he hr) (integrable_const _) hb).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

theorem regular_lt_one (hd : 1 < d) (he : 0 < η) (hr : 0 < r) :
    regular d r η < 1 := by
  refine (regular_le hd he hr).trans_lt ?_
  rw [div_lt_one (by positivity)]
  exact lt_add_of_pos_right _ (sq_pos_of_pos he)

/-- Apply the strict comparison to constant profiles, keeping η fixed
throughout. Only the trial displacement tends to zero. -/
theorem strict_mono (hd : 1 < d) (he : 0 < η) (hr : 0 < r) (hru : r < u) :
    regular d r η < regular d u η := by
  have hu := hr.trans hru
  let A := star hd hr hu he
  let B := (A.sample false).pairMoment (1/2)
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ha' : (1/2:ℝ) < 1 := by norm_num
  refine LocalCompare.strict (f := fun _ => regular d r η) (g := fun _ => regular d u η)
    (B := B) hr hru tendsto_const_nhds tendsto_const_nhds
    (regular_lt_one hd he hr) ha ha' zero_lt_one ?_
  intro _ _ _ t ht ht'
  exact A.gain false true he hr hu ht ht' ha ha'
    (pair_mean hd hr hu he false) (pair_mean hd hr hu he true) le_rfl

theorem mono (hd : 1 < d) (he : 0 < η) (hr : 0 < r) (hru : r ≤ u) :
    regular d r η ≤ regular d u η := by
  rcases hru.eq_or_lt with h | h
  · rw [h]
  exact (strict_mono hd he hr h).le

end SpectralEdge.TreeSpace
