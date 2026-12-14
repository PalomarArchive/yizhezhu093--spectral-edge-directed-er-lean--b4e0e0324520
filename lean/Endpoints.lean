module

public import Profile
public import LaplaceBounds

@[expose] public section

noncomputable section
namespace SpectralEdge.Profile
open Filter Topology Real MeasureTheory Cavity
variable {d s : ℝ} {η F : ℕ → ℝ} {p : Filter ℕ} [p.NeBot]
    {L : ∀ n, Law d s (η n) (F n)} {S : Shape d}

lemma small_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t/c) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_div] using h0.div_const c
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos ht hc

lemma big_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t/c) atTop atTop := by
  simpa only [div_eq_mul_inv, mul_comm] using
    (tendsto_id.const_mul_atTop (inv_pos.mpr hc) :
      Tendsto (fun t : ℝ => c⁻¹ * t) atTop atTop)

theorem Along.lower (h : Along L p S) (hs : 0 < s) (t : ℝ) (ht : 0 < t) :
    (1 - S.y (2 / t)) * S.y (t/(2*s)) ≤ S.u t := by
  have ha : 0 < 2 / t := by positivity
  have hb : 0 < t/(2*s) := by positivity
  refine le_of_tendsto_of_tendsto (((h.y _ ha).const_sub 1).mul (h.y _ hb)) (h.u _ ht) ?_
  exact Eventually.of_forall fun n =>
    LaplaceBounds.lower (L n) hs ht ha (by rw [div_mul_cancel₀ _ ht.ne'])

theorem Along.upper (h : Along L p S) (hs : 0 < s) (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    S.u t ≤ (1 - S.y (c/t)) * S.y (t/s) + c := by
  have ha := div_pos hc ht
  have hb := div_pos ht hs
  refine le_of_tendsto_of_tendsto (h.u _ ht)
    ((((h.y _ ha).const_sub 1).mul (h.y _ hb)).add_const c) ?_
  refine Eventually.of_forall fun n => ?_
  simpa only [mul_div_cancel₀ _ ht.ne'] using LaplaceBounds.upper (L n) hs ht ha

/-- The cap at time t probes the message at scale 1/t. Its complement
at time c/t probes the opposite endpoint. Take t to its two extremes
with c fixed, then let the additive error c decrease to zero. -/
theorem Along.endpoint (h : Along L p S) (hs : 0 < s)
    {f g : Filter ℝ} [f.NeBot] {x y : ℝ} (hp : ∀ᶠ t in f, 0 < t)
    (hlim : Tendsto S.u f (𝓝 x)) (hy : Tendsto S.y g (𝓝 (poisson d y)))
    (hscale : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => t/c) f f)
    (hflip : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => c/t) f g) :
    x = exp (-(d*y)) * (1 - exp (-(d*x))) := by
  have hy' : Tendsto S.y f (𝓝 (poisson d x)) :=
    (poisson_cont d).continuousAt.tendsto.comp hlim
  have htest (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
      Tendsto (fun t => (1 - S.y (c/t))*S.y (t/k)) f
        (𝓝 (exp (-(d*y)) * (1-exp (-(d*x))))) := by
    have ht := ((hy.comp (hflip c hc)).const_sub 1).mul (hy'.comp (hscale k hk))
    simpa only [Function.comp_def, poisson, sub_sub_cancel] using ht
  refine le_antisymm ?_ (le_of_tendsto_of_tendsto
    (htest 2 (2*s) (by norm_num) (by positivity)) hlim (hp.mono (h.lower hs)))
  have hub (c : ℝ) (hc : 0 < c) :
      x ≤ exp (-(d*y)) * (1-exp (-(d*x))) + c :=
    le_of_tendsto_of_tendsto hlim ((htest c s hc hs).add_const c)
      (hp.mono fun t ht => h.upper hs c t hc ht)
  have h0 : Tendsto (fun c : ℝ => c) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  simpa only [add_zero] using ge_of_tendsto
    (h0.const_add (exp (-(d*y)) * (1-exp (-(d*x))))) (hpos.mono hub)

theorem Along.endpoints (h : Along L p S) (hs : 0 < s) :
    S.a = exp (-(d*S.b)) * (1 - exp (-(d*S.a))) ∧
    S.b = exp (-(d*S.a)) * (1 - exp (-(d*S.b))) := by
  constructor
  · apply h.endpoint (f := 𝓝[>] (0:ℝ)) (g := atTop) hs self_mem_nhdsWithin S.low S.y_infty (fun _ hc => small_scale hc)
    intro c hc
    simpa only [div_eq_mul_inv] using
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hc)
  · apply h.endpoint hs (eventually_gt_atTop 0) S.high S.y_zero (fun _ hc => big_scale hc)
    intro c hc
    have ht := (small_scale (inv_pos.mpr hc)).comp
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
    simpa only [Function.comp_def, div_eq_mul_inv, inv_inv, mul_comm] using ht

theorem Along.positive (h : Along L p S) (hd : 1 < d) (hs : 0 < s)
    (hsd : s < d) (he : ∀ n, 0 < η n) : 0 < S.b := by
  obtain ⟨t, k, ht, hk, hy⟩ := uniform_y hd hs hsd
  have hb : 0 < S.y t :=
    hk.trans_le (ge_of_tendsto (h.y _ ht) (Eventually.of_forall fun n => hy (he n) (L n)))
  have hu : 0 < S.u t := by
    by_contra! hle
    have h0 := le_antisymm hle (S.nn t)
    simp [Shape.y, poisson, h0] at hb
  exact hu.trans_le (S.upper t)

end SpectralEdge.Profile
end
