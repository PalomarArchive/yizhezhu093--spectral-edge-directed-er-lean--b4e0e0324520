module

public import HeavyStep
public import HeavyDraw

/-!
# Total variation coupling with the random heavy-vertex model

There are floor((log n)^2) draws. The one-step bound is uniform over all
sets previously drawn and all events E, so no independence between the
one-step errors is required.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset Real Filter Topology
variable {n k : ℕ} {d q t : ℝ}

theorem iterate (h : Params d q n) (hq : 256 ≤ q) (ht : 1 ≤ t)
    (hn : (n:ℝ) = exp (16*t)) (he : q^2 = 16*t)
    (T : Finset (Fin n)) (hk : 2*(T.card+k) ≤ n) (E : Set (Ω n)) :
    (fixed d q T).real E ≤ (draw d q k T).real E + k * (3*exp (-t)) := by
  induction k generalizing T with
  | zero => simp [draw]
  | succ k ih =>
    have hs : (n:ℝ) ≤ 2*((remaining T).card : ℝ) := by
      exact_mod_cast (show n ≤ 2*(remaining T).card by rw [remaining_card]; omega)
    have hp : 0 < ((remaining T).card : ℝ) := by linarith only [h.n_pos,hs]
    have hne : (remaining T).Nonempty := card_pos.mp (by exact_mod_cast hp)
    apply (one_step h hq ht hn he (remaining T) T hs E).trans
    have hb (i : Fin n) (hi : i ∈ remaining T) :
        (fixed d q (insert i T)).real E ≤
          (draw d q k (insert i T)).real E + k * (3*exp (-t)) := by
      apply ih
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
      omega
    have hc := div_le_div_of_nonneg_right (sum_le_sum hb) hp.le
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hp.ne',
      ← draw_step d q k T hne E] at hc
    apply (add_le_add_left hc _).trans_eq
    push_cast
    ring

def scale (n : ℕ) := log (n:ℝ) / 16

theorem bound (hd : 1 < d) (hq : 256 ≤ intensity n) (hqd : d ≤ intensity n)
    (hn : 0 < n) (hk : 2*depth n ≤ n) (E : Set (Ω n)) :
    |(law d n).real E - (mixture d n).real E| ≤
      768 * (scale n ^2 * exp (-scale n)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h₀ : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have he : intensity n ^ 2 = 16*scale n := by
    rw [intensity,Real.sq_sqrt h₀,scale];ring
  have h₁ : (n:ℝ) = exp (16*scale n) := by
    rw [scale, mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0),exp_log hn']
  have ht : 1 ≤ scale n := by nlinarith
  have hp : Params d (intensity n) n := by
    refine ⟨hd,hqd,?_⟩
    have hq₂ : intensity n ^2 = log (n:ℝ) := Real.sq_sqrt h₀
    nlinarith [Real.log_le_sub_one_of_pos hn']
  have hab (F : Set (Ω n)) : (law d n).real F ≤
      (mixture d n).real F + 768 * (scale n ^2 * exp (-scale n)) := by
    have hx := iterate (k := depth n) hp hq ht h₁ he ∅ (by simpa using hk) F
    rw [fixed_empty] at hx
    apply hx.trans
    apply add_le_add le_rfl
    have hb : (depth n : ℝ) ≤ log (n:ℝ)^2 := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right hb (show 0 ≤ 3*exp (-scale n) by positivity)).trans_eq ?_
    unfold scale
    ring
  have hc := hab Eᶜ
  have hm : MeasurableSet E := (Set.to_countable _).measurableSet
  rw [measureReal_compl hm,measureReal_compl hm,probReal_univ,
    probReal_univ] at hc
  exact abs_le.mpr (by constructor <;> linarith only [hc,hab E])

theorem depth_small : ∀ᶠ n in atTop, 2*depth n ≤ n := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop (0:ℕ), h.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)] with n hn h'
  have hp : 0 < (n:ℝ) := by positivity
  have hb : (depth n : ℝ) ≤ log (n:ℝ)^2 := Nat.floor_le (by positivity)
  change log (n:ℝ)^2 * exp (-log (n:ℝ)) < 1/2 at h'
  rw [Real.exp_neg,Real.exp_log hp,← div_eq_mul_inv,div_lt_iff₀ hp] at h'
  exact_mod_cast (show (2:ℝ) * depth n ≤ n by linarith)

theorem tv (hd : 1 < d) :
    Tendsto (fun n => ⨆ E : Set (Ω n), |(law d n).real E - (mixture d n).real E|)
      atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto scale atTop atTop := hl.atTop_div_const (by norm_num : (0:ℝ) < 16)
  have hq : Tendsto intensity atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hl.eventually (eventually_ge_atTop (b^2))] with n h
    exact Real.le_sqrt_of_sq_le h
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hs).const_mul (768:ℝ)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n => le_ciSup_of_le (Set.finite_range _).bddAbove
      (∅ : Set (Ω n)) (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ),depth_small,
      hq.eventually (eventually_ge_atTop 256),hq.eventually (eventually_ge_atTop d)]
      with n hn hk hq₁ hq₂
    exact ciSup_le (bound hd hq₁ hq₂ hn hk)

end SpectralEdge.Heavy
end
