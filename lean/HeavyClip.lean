module

public import HeavyLaw

/-!
# Truncated second moment for a uniform mixture of likelihood ratios

The estimate only uses a three-halves moment on a single alternative
and mixed second moments for two distinct alternatives.
-/

@[expose] public section

namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset
noncomputable section

variable {n : ℕ} {P : Measure (Ω n)} [IsProbabilityMeasure P]
variable {S : Finset (Fin n)} {B δ : ℝ} {L : Fin n → Ω n → ℝ}

def clippedMean (S : Finset (Fin n)) (B : ℝ) (L : Fin n → Ω n → ℝ) (ω : Ω n) :=
  (∑ i ∈ S, min (L i ω) B) / S.card

private theorem clip_cost {x : ℝ} (hx : 0 ≤ x) (hb : 0 < B) :
    x - min x B ≤ (x * Real.sqrt x) / Real.sqrt B := by
  rcases le_total x B with h|h
  · rw [min_eq_left h,sub_self]
    positivity
  · refine (sub_le_self x (le_min hx hb.le)).trans ?_
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt B)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hx

private theorem clipped_first (hs : 0 < (S.card : ℝ)) (hb : 0 < B)
    (hl : ∀ i ω, 0 ≤ L i ω) (hu : ∀ i, (∫ ω, L i ω ∂P) = 1)
    (hf : ∀ i, (∫ ω, L i ω * Real.sqrt (L i ω) ∂P) / Real.sqrt B ≤ δ^2) :
    1-δ^2 ≤ ∫ ω, clippedMean S B L ω ∂P := by
  have hm (i : Fin n) : 1-δ^2 ≤ ∫ ω, min (L i ω) B ∂P := by
    have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
      (fun ω => clip_cost (hl i ω) hb)
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hu, integral_div] at h
    linarith only [h,hf i]
  have h := sum_le_sum (s := S) (fun i _ => hm i)
  rw [sum_const,nsmul_eq_mul] at h
  unfold clippedMean
  rw [integral_div,integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    le_div_iff₀ hs,mul_comm]
  exact h

private theorem clipped_second (hs : 0 < (S.card : ℝ)) (hb : 0 < B)
    (hsz : B / S.card ≤ 2*δ^2)
    (hl : ∀ i ω, 0 ≤ L i ω) (hu : ∀ i, (∫ ω, L i ω ∂P) = 1)
    (hc : ∀ i j, i ≠ j → (∫ ω, L i ω * L j ω ∂P) ≤ 1+3*δ^2) :
    (∫ ω, clippedMean S B L ω ^2 ∂P) ≤ 1+5*δ^2 := by
  let X := fun i ω => min (L i ω) B
  have hq (i j : Fin n) : (∫ ω, X i ω * X j ω ∂P) ≤
      1 + 3*δ^2 + (if i = j then B else 0) := by
    by_cases h : i = j
    · subst j
      have he : (∫ ω, X i ω * X i ω ∂P) ≤ ∫ ω, L i ω * B ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite (fun ω =>
          mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hl _ _) hb.le) (hl _ _))
      rw [integral_mul_const,hu,one_mul] at he
      rw [if_pos rfl]
      exact he.trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg h,add_zero]
      exact (integral_mono Integrable.of_finite Integrable.of_finite (fun ω =>
        mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (hl _ _) hb.le)
          (hl _ _))).trans (hc i j h)
  have hm (i : Fin n) (hi : i ∈ S) : (∫ ω, ∑ j ∈ S, X i ω * X j ω ∂P) ≤
      S.card * (1 + 3*δ^2) + B := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    refine (sum_le_sum (fun j _ => hq i j)).trans_eq ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    simp [hi]
  have h := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at h
  change (∫ ω, ((∑ i ∈ S, X i ω)/S.card)^2 ∂P) ≤ _
  simp_rw [div_pow,sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    div_le_iff₀ (mul_pos hs hs)]
  apply h.trans
  have ha := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp hsz) hs.le
  linarith only [ha]

theorem clipped_absolute (hs : 0 < (S.card : ℝ)) (hb : 0 < B) (hd : 0 < δ)
    (hsz : B / S.card ≤ 2*δ^2)
    (hl : ∀ i ω, 0 ≤ L i ω) (hu : ∀ i, (∫ ω, L i ω ∂P) = 1)
    (hf : ∀ i, (∫ ω, L i ω * Real.sqrt (L i ω) ∂P) / Real.sqrt B ≤ δ^2)
    (hc : ∀ i j, i ≠ j → (∫ ω, L i ω * L j ω ∂P) ≤ 1+3*δ^2) :
    (∫ ω, |1 - clippedMean S B L ω| ∂P) ≤ 3*δ := by
  let g := clippedMean S B L
  have hp (ω : Ω n) : 6*δ * |1-g ω| ≤ (1+9*δ^2) - 2*g ω + g ω ^2 := by
    nlinarith only [sq_nonneg (3*δ-|1-g ω|),sq_abs (1-g ω)]
  have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hp
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 6*δ by positivity)
  unfold g at h
  linarith only [h,clipped_first hs hb hl hu hf,clipped_second hs hb hsz hl hu hc,sq_nonneg δ]

end
end SpectralEdge.Heavy
