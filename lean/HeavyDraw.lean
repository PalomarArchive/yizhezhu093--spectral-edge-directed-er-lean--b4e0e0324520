module

public import HeavyLaw

/-!
# Sampling the heavy vertices without replacement

At each step choose uniformly from the vertices not yet drawn. When no
vertices remain, all subsequent draws leave the planted set unchanged.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset Real
open scoped ENNReal

variable {n : ℕ}

def remaining (T : Finset (Fin n)) := univ \ T

theorem remaining_card (T : Finset (Fin n)) : (remaining T).card = n - T.card := by
  rw [remaining,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

def draw (d q : ℝ) : ℕ → Finset (Fin n) → Measure (Ω n)
  | 0, T => fixed d q T
  | k+1, T =>
      if (remaining T).Nonempty then
        ENNReal.ofReal (1/(remaining T).card : ℝ) •
          ∑ i ∈ remaining T, draw d q k (insert i T)
      else fixed d q T

instance draw_prob (d q : ℝ) (k : ℕ) (T : Finset (Fin n)) :
    IsProbabilityMeasure (draw d q k T) := by
  induction k generalizing T with
  | zero => rw [draw]; infer_instance
  | succ k ih =>
    rw [draw]
    split
    next hs =>
      constructor
      simp only [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
        measure_univ,sum_const,nsmul_eq_mul,mul_one]
      have hp : 0 < ((remaining T).card : ℝ) := by exact_mod_cast card_pos.mpr hs
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        one_div,inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]
    · infer_instance

theorem draw_step (d q : ℝ) (k : ℕ) (T : Finset (Fin n)) (hs : (remaining T).Nonempty)
    (E : Set (Ω n)) :
    (draw d q (k+1) T).real E =
      (∑ i ∈ remaining T, (draw d q k (insert i T)).real E) / (remaining T).card := by
  rw [Measure.real,draw,if_pos hs,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),one_div,inv_mul_eq_div]
  rfl

/-- The number of heavy vertices and the numerator of the heavy entry probability. -/
def depth (n : ℕ) : ℕ := ⌊(log (n:ℝ))^2⌋₊
def intensity (n : ℕ) := Real.sqrt (log (n:ℝ))

def mixture (d : ℝ) (n : ℕ) := draw d (intensity n) (depth n) (∅ : Finset (Fin n))

instance mixture_prob (d : ℝ) (n : ℕ) : IsProbabilityMeasure (mixture d n) := by
  unfold mixture
  infer_instance

end SpectralEdge.Heavy
end
