module

public import LocalCompare

/-!
## Averaging the one-endpoint comparison and sending η to zero

The number of ordinary edges may vary from sample to sample. Only
the three signed fluxes, pair weights and one negative moment need
to be integrable; no local energy or loss integrability is assumed.
-/

@[expose] public section

namespace SpectralEdge.LocalCompare
open Transport Variation Real MeasureTheory Filter Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : Ω → ℕ} {η r u t α F G B ρ : ℝ}

private lemma mean_bound {p q ab bc ac : Ω → ℝ} (ht : 0 < t) (ha : 0 < α)
    (hab : Integrable ab P) (hab₀ : (∫ ω, ab ω ∂P) = 0)
    (hbc : Integrable bc P) (hbc₀ : (∫ ω, bc ω ∂P) = 0)
    (hac : Integrable ac P) (hac₀ : (∫ ω, ac ω ∂P) = 0)
    (hm : Integrable (fun ω => p ω ^ (-α)) P)
    (hmB : (∫ ω, p ω ^ (-α) ∂P) ≤ B)
    (hp : Integrable p P) (hpF : (∫ ω, p ω ∂P) = F)
    (hq : Integrable q P) (hqG : (∫ ω, q ω ∂P) = G)
    (h : ∀ ω, log (u / r) * (raised (p ω) t - q ω) ≤
      ab ω + bc ω - ac ω + ((2*t^2 + t^(1+α)/α * p ω^(-α))/2)) :
    t * (2*log (u / r)*(1-F) - (2*t + t^α/α*B)) ≤ 2*log (u / r)*(G-F) := by
  have hr : Integrable (fun ω => raised (p ω) t) P :=
    hp.add (((integrable_const (1:ℝ)).sub hp).const_mul t)
  have hc : Integrable (fun _ : Ω => 2*t^2) P := integrable_const _
  have hf := (hab.add hbc).sub hac
  have hcost := hc.add (hm.const_mul (t^(1+α)/α))
  have hi := integral_mono ((hr.sub hq).const_mul (log (u/r))) (hf.add (hcost.div_const 2)) h
  rw [integral_const_mul, integral_sub' hr hq, mean_raised hp, hpF, hqG,
    integral_add' hf (hcost.div_const 2), integral_div, integral_sub' (hab.add hbc) hac, integral_add' hab hbc,
    hab₀, hbc₀, hac₀, integral_add' hc (hm.const_mul _), integral_const_mul (t^(1+α)/α),
    integral_const, probReal_univ, one_smul, Real.rpow_add ht, Real.rpow_one] at hi
  have hb := mul_le_mul_of_nonneg_left hmB (show 0 ≤ t*t^α/α by positivity)
  unfold raised at hi
  simp only [div_eq_mul_inv] at hi hb ⊢
  linarith only [hi, hb]

/-- Once the signed fluxes have zero expectation, the transfer pays
only the explicitly bounded second-order and small-moment costs. -/
theorem integrated (hr : 0 < r) (hu : 0 < u) (he : 0 < η)
    (ht : 0 < t) (ht' : t < 1/2) (ha : 0 < α) (ha' : α < 1)
    (a : ∀ ω, Optimal (n ω) η r) (b : ∀ ω, Optimal (n ω) η u) :
    let c := fun ω => (a ω).toFeasible.trial t ht ht'
    Integrable (fun ω => (a ω).flux (b ω).toFeasible) P →
    (∫ ω, (a ω).flux (b ω).toFeasible ∂P) = 0 →
    Integrable (fun ω => (b ω).flux (c ω)) P →
    (∫ ω, (b ω).flux (c ω) ∂P) = 0 →
    Integrable (fun ω => (a ω).flux (c ω)) P →
    (∫ ω, (a ω).flux (c ω) ∂P) = 0 →
    Integrable (fun ω => (a ω).x (some 0) ^ (-α)) P →
    (∫ ω, (a ω).x (some 0) ^ (-α) ∂P) ≤ B →
    Integrable (fun ω => (a ω).x (some 0)) P →
    (∫ ω, (a ω).x (some 0) ∂P) = F →
    Integrable (fun ω => (b ω).x (some 0)) P →
    (∫ ω, (b ω).x (some 0) ∂P) = G →
    t * (2*log (u / r)*(1-F) - (2*t + t^α/α*B)) ≤ 2*log (u / r)*(G-F) := by
  intro c hab hab₀ hbc hbc₀ hac hac₀ hm hmB hp hpF hq hqG
  refine mean_bound (p := fun ω => (a ω).x (some 0))
    (q := fun ω => (b ω).x (some 0)) ht ha hab hab₀ hbc hbc₀ hac hac₀ hm hmB
    hp hpF hq hqG ?_
  intro ω
  rw [← (a ω).trial_pair ht ht']
  exact bound hr hu he ht ht' ha ha' (a ω) (b ω)

/-- Fix the transfer size once, using the uniform bound B, and only
then take the limit in the regularization parameter. -/
theorem strict {f g : ℝ → ℝ}
    (hr : 0 < r) (hu : r < u)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 F)) (hg : Tendsto g (𝓝[>] 0) (𝓝 G))
    (htail : F < 1) (ha : 0 < α) (_ha' : α < 1) (hρ : 0 < ρ)
    (hgain : ∀ η : ℝ, 0 < η → η < ρ → ∀ t : ℝ, 0 < t → t < 1/2 →
      t * (2*log (u/r)*(1-f η) - (2*t + t^α/α*B)) ≤ 2*log (u/r)*(g η-f η)) :
    F < G := by
  let L := 2*log (u/r)
  have hL : 0 < L := mul_pos (by norm_num) (log_pos ((one_lt_div hr).mpr hu))
  have hlim : Tendsto (fun t : ℝ => 2*t + t^α/α*B) (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 α (Or.inr ha.le)).tendsto
    have hi : Tendsto (fun t : ℝ => t) (𝓝 (0:ℝ)) (𝓝 0) := tendsto_id
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Real.zero_rpow ha.ne', mul_zero, zero_div, zero_mul, zero_add]
      using (hi.const_mul (2:ℝ)).add ((hp.div_const α).mul_const B)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hhalf : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨t, ht, ht', hcost⟩ :=
    (hpos.and (hhalf.and (hlim.eventually_lt_const (mul_pos hL (sub_pos.mpr htail))))).exists
  let K := 2*t + t^α/α*B
  have left : Tendsto (fun η => t*(L*(1-f η)-K)) (𝓝[>] 0) (𝓝 (t*(L*(1-F)-K))) :=
    (((tendsto_const_nhds.sub hf).const_mul L).sub_const K).const_mul t
  have right := (hg.sub hf).const_mul L
  have h : t*(L*(1-F)-K) ≤ L*(G-F) := by
    refine le_of_tendsto_of_tendsto left right ?_
    filter_upwards [hpos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with η hη hη'
    exact hgain η hη hη' t ht ht'
  have hprod := (mul_pos ht (sub_pos.mpr hcost)).trans_le h
  exact sub_pos.mp (pos_of_mul_pos_right hprod hL.le)

end
end SpectralEdge.LocalCompare
