module

public import NoEscape

/-!
## Uniform positive moments from the Poisson recursion

A failure of uniform small-ball control produces a sequence with
vanishing regularization and thresholds increasing to 1/d. The profile
argument rules out this sequence. We then absorb the term containing the
message moment and use independence at the root to control the pair weight.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Profile
open Filter Topology Real MeasureTheory

variable {d s : ℝ} {f : ℝ → ℝ}

/-- A single small-ball bound works simultaneously for all sufficiently
small positive regularizations, on their respective probability spaces. -/
theorem uniform_small_ball (hd : 1 < d) (hs : 0 < s) (hsd : s < d)
    (S : ∀ e : ℝ, 0 < e → Moment.Samples d s e)
    (law : ∀ e he, PoissonRoot (S e he) (f e))
    (hb : ∀ e he, Balanced ((law e he).law hs)) :
    ∃ δ η₀ c : ℝ, 0 < δ ∧ 0 < η₀ ∧ 0 < c ∧ d*c < 1 ∧
      ∀ e : ℝ, ∀ he : 0 < e, e < η₀ → (S e he).cdf δ ≤ c := by
  by_contra h
  push_neg at h
  have hd' := zero_lt_one.trans hd
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp : ∀ n, 0 < u n := fun n => by unfold u; positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c (n : ℕ) := 1 / (d + u n)
  have hcp : ∀ n, 0 < c n := fun n => one_div_pos.mpr (add_pos hd' (hp n))
  have hcl : ∀ n, d * c n < 1 := by
    intro n
    unfold c
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (add_pos hd' (hp n)), one_mul]
    exact lt_add_of_pos_right _ (hp n)
  choose η he hl hbad using fun n => h (u n) (u n) (c n) (hp n) (hp n) (hcp n) (hcl n)
  have hz : Tendsto η atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu (fun n => (he n).le) (fun n => (hl n).le)
  exact impossible (η := η) (F := f ∘ η) (fun n => (law _ (he n)).law hs)
    hd hs hsd he hz (fun n => hb _ (he n)) u hp hu hbad

/-- Uniformly bound the positive moment of the message and the negative
moment of the pair weight, with neither a subsequence hypothesis nor a
prescribed exponent. -/
theorem uniform_bounds (hd : 1 < d) (hs : 0 < s) (hsd : s < d)
    (S : ∀ e : ℝ, 0 < e → Moment.Samples d s e)
    (law : ∀ e he, PoissonRoot (S e he) (f e))
    (hb : ∀ e he, Balanced ((law e he).law hs)) :
    ∃ α η₀ B : ℝ, 0 < α ∧ α < 1 ∧ 0 < η₀ ∧ 0 < B ∧
      ∀ e : ℝ, ∀ he : 0 < e, e < η₀ →
        (S e he).xMoment α ≤ B ∧ (S e he).pairMoment α ≤ B := by
  obtain ⟨δ, ρ, c, hδ, hρ, hc, hdc, hball⟩ := uniform_small_ball hd hs hsd S law hb
  obtain ⟨α, hα, hα', hslack⟩ := Moment.choose_exponent hs hdc
  let K := (δ^(-α) + c*s^(-α)) / (1 - d*c*s^(-α))
  let J := 1 + s^(-α) * (1 + d*K)^2
  have hK : 0 < K := div_pos
    (add_pos (rpow_pos_of_pos hδ _) (mul_pos hc (rpow_pos_of_pos hs _))) (sub_pos.mpr hslack)
  refine ⟨α, min ρ 1, max K J, hα, hα', lt_min hρ zero_lt_one,
    hK.trans_le (le_max_left _ _), ?_⟩
  intro e he hsmall
  obtain ⟨heρ, he'⟩ := lt_min_iff.mp hsmall
  have hu : 0 ≤ (S e he).uMoment α :=
    integral_nonneg fun ω => rpow_nonneg ((S e he).nonnegU ω) _
  have hsub := ((S e he).u_bound hs he hα hα').2
  have hx : (S e he).xMoment α ≤ K := by
    refine Moment.absorb hs hc he he' hα hslack ?_ hsub
    refine ((S e he).split_bound hs he hα hα' hδ).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hball e he heρ) (rpow_pos_of_pos hs _).le) hu)
  have hu' : (S e he).uMoment α ≤ 1 + d*K := hsub.trans
    (add_le_add (rpow_le_one he.le he'.le hα.le)
      (mul_le_mul_of_nonneg_left hx (zero_lt_one.trans hd).le))
  have hp : (S e he).pairMoment α ≤ J := by
    refine ((S e he).pair_bound hs he hα hα').2.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu hu' 2) (rpow_pos_of_pos hs _).le)
  exact ⟨hx.trans (le_max_left _ _), hp.trans (le_max_right _ _)⟩

end SpectralEdge.Profile
end
