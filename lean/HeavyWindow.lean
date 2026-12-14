module

public import HeavyTV
public import BottomScale

/-! # From a uniform conditional bound to the heavy-mixture window -/

@[expose] public section

namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset Filter Topology
noncomputable section

variable {n : ℕ} {d a ε q δ : ℝ} {z : ℂ}

def bad (z : ℂ) (a ε : ℝ) (n : ℕ) : Set (Ω n) :=
  {ω | ∃ I : Finset (Fin n), I.card = ⌊a*n⌋₊+1 ∧
    ε*n < ∑ i ∈ I, -Real.log (Hermitization.singular (ModelMoment.shifted z ω) i)}

private theorem draw_uniform (E : Set (Ω n)) (k : ℕ) (S : Finset (Fin n))
    (hk : S.card + k ≤ n)
    (h : ∀ T : Finset (Fin n), T.card = S.card + k → (fixed d q T).real E ≤ δ) :
    (draw d q k S).real E ≤ δ := by
  induction k generalizing S with
  | zero => exact h _ rfl
  | succ k ih =>
    have hs : (remaining S).Nonempty := card_pos.mp (by rw [remaining_card]; omega)
    have hp : 0 < ((remaining S).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    rw [draw_step d q k S hs E,div_le_iff₀ hp,mul_comm δ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
    exact ih _ (by omega) (fun T hT => h _ (by omega))

theorem bad_limit (hd : 1 < d) (E : ∀ n, Set (Ω n)) (err : ℕ → ℝ)
    (hE : Tendsto (fun n => (law d n).real (E n)) atTop (𝓝 0))
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n), T.card = Bottom.finish n →
      (fixed d (intensity n) T).real (bad z a ε n \ E n) ≤ err n) :
    Tendsto (fun n => mixture d n (bad z a ε n)) atTop (𝓝 0) := by
  have hlim := herr.add (hE.add (tv hd))
  rw [zero_add,zero_add] at hlim
  have ht : Tendsto (fun n => (mixture d n).real (bad z a ε n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg)
    filter_upwards [h,depth_small] with n hn hs
    have hsub : bad z a ε n ⊆ (bad z a ε n \ E n) ∪ E n := fun ω hω =>
      or_iff_not_imp_right.mpr fun h' => ⟨hω,h'⟩
    apply le_trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
    refine add_le_add ?_ ?_
    · apply draw_uniform _ (depth n) ∅ (by rw [card_empty]; omega)
      intro T hT
      rw [card_empty, zero_add] at hT
      exact hn T hT
    · rw [← sub_le_iff_le_add']
      apply le_trans (le_abs_self _)
      rw [abs_sub_comm]
      exact le_ciSup (f := fun F : Set (Ω n) => |(law d n).real F - (mixture d n).real F|)
        (Set.finite_range _).bddAbove (E n)
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

end
end SpectralEdge.Heavy
