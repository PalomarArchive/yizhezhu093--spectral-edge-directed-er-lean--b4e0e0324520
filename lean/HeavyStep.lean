module

public import HeavyMoment
public import HeavyClip

/-! # One random heavy vertex, with explicit truncation scale -/

@[expose] public section

namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset Real
noncomputable section

variable {n : ℕ} {d q t : ℝ}

private theorem power_exp (x : ℝ) : exp (x*2) = exp x ^ 2 := by
  rw [mul_two,exp_add,sq]

private theorem overlap_small (ht : 1 ≤ t) :
    16*t ≤ exp (14*t) := by
  rw [show 14*t = 7*t*2 by ring,power_exp]
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (7*t)) 2)
  nlinarith

private theorem cross_small (ht : 1 ≤ t) (hn : (n:ℝ) = exp (16*t))
    (he : q^2 = 16*t) :
    (1 + q^2/n)^2 ≤ 1+3*exp (-t)^2 := by
  have hp : q^2/n ≤ exp (-t)^2 := by
    rw [he,hn,← power_exp,div_le_iff₀ (exp_pos _),← exp_add,show -t*2+16*t = 14*t by ring]
    exact overlap_small ht
  have h1 : exp (-t)^2 ≤ 1 := by rw [← power_exp]; exact exp_le_one_iff.mpr (by linarith)
  have hq : 0 ≤ q^2/n := by positivity
  nlinarith

private theorem diagonal_small (ht : 1 ≤ t) (hn : (n:ℝ) = exp (16*t))
    {m : ℝ} (hm : (n:ℝ) ≤ 2*m) :
    exp (8*t)/m ≤ 2 * exp (-t)^2 := by
  rw [hn] at hm
  have h0 : 0 < m := by linarith only [hm,exp_pos (16*t)]
  rw [div_le_iff₀ h0,← power_exp,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
  rw [← exp_add,Real.exp_le_exp]
  linarith

private theorem scale_small (hq : 256 ≤ q) (he : q^2 = 16*t) :
    exp (2*q*Real.sqrt q) / Real.sqrt (exp (8*t)) ≤ exp (-t)^2 := by
  have hq' : 0 ≤ q := by linarith
  have h₁ : 16*Real.sqrt q ≤ q := by
    apply (sq_le_sq₀ (by positivity) hq').mp
    rw [mul_pow,Real.sq_sqrt hq']
    nlinarith
  rw [show 8*t=4*t*2 by ring, power_exp,Real.sqrt_sq (exp_pos _).le,
    ← exp_sub,← power_exp,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hq']

theorem one_step (h : Params d q n) (hq : 256 ≤ q) (ht : 1 ≤ t)
    (hn : (n:ℝ) = exp (16*t)) (he : q^2 = 16*t)
    (S T : Finset (Fin n)) (hs : (n:ℝ) ≤ 2*(S.card : ℝ)) (E : Set (Ω n)) :
    (fixed d q T).real E ≤
      (∑ i ∈ S, (fixed d q (insert i T)).real E)/S.card + 3*exp (-t) := by
  have hs' : 0 < (S.card : ℝ) := by linarith only [h.n_pos,hs]
  let B := exp (8*t)
  let L := likelihood d q T
  let F (ω : Ω n) := E.indicator (fun _ => (1:ℝ)) ω
  have ha : (∫ ω, |1-clippedMean S B L ω| ∂fixed d q T) ≤ 3*exp (-t) :=
    clipped_absolute hs' (exp_pos _) (exp_pos _) (diagonal_small ht hn hs)
      (like_nn d q T) (h.unit_mass T)
      (fun i => (div_le_div_of_nonneg_right (h.fractional T i) (Real.sqrt_nonneg _)).trans
        (scale_small hq he))
      (fun _ _ hij => (h.overlap T hij).trans (cross_small ht hn he))
  have hi (ω : Ω n) : F ω ≤
      (∑ i ∈ S, L i ω * F ω) / S.card + |1-clippedMean S B L ω| := by
    by_cases hω : ω ∈ E
    · have hf : F ω = 1 := Set.indicator_of_mem hω _
      simp only [hf,mul_one]
      have h₁ : clippedMean S B L ω ≤ (∑ i ∈ S, L i ω)/S.card :=
        div_le_div_of_nonneg_right (sum_le_sum fun _ _ => min_le_left _ _) hs'.le
      linarith only [h₁,le_abs_self (1-clippedMean S B L ω)]
    · have hf : F ω = 0 := Set.indicator_of_notMem hω _
      simp [hf, abs_nonneg]
  have hm : MeasurableSet E := (Set.to_countable _).measurableSet
  have hm' (i : Fin n) : (∫ ω, L i ω * F ω ∂fixed d q T) = (fixed d q (insert i T)).real E := by
    rw [show L = likelihood d q T from rfl,h.density T i F]
    exact integral_indicator_one hm
  have hb := integral_mono (μ := fixed d q T) Integrable.of_finite Integrable.of_finite hi
  rw [show (∫ ω, F ω ∂fixed d q T) = _ from integral_indicator_one hm,
    integral_add Integrable.of_finite Integrable.of_finite,integral_div,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hb
  simp_rw [hm'] at hb
  exact hb.trans (add_le_add le_rfl ha)

end
end SpectralEdge.Heavy
