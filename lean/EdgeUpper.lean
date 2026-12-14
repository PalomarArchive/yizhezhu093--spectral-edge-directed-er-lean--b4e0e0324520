module

public import BernTail
public import EdgeSeries
public import EigenChar

/-!
## Exterior exclusion from fixed-length trace estimates

For r > 1/d inside the reciprocal spectral circle, bound the random
determinant and its finite trace correction on a slightly larger disk.
First choose a probability tolerance. This fixes a common norm bound B
and hence a *fixed* number m of traces. Only then take n to infinity.
-/

@[expose] public section

namespace SpectralEdge.EdgeUpper
open MeasureTheory Finset Filter Topology Bernoulli ModelEdge RandomCharpoly EdgeSeries
open scoped ENNReal
noncomputable section

variable {d r R C : ℝ} {a n : ℕ}

private def budget (d R : ℝ) (m : ℕ) (ω : Ω n) :=
  overhead R 0 ω + gauge d R (eig ω) m

private theorem exclusion (hd : 0 < d) (hr : 0 < r) (h1 : 1 < d*r) (hR : r < R) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ ω : Ω n,
      budget d R m ω ≤ B → radius ω 1 ≤ 1/r := by
  have hp := hr.trans hR
  filter_upwards [eventually_simple hd hr h1 hR B] with m hm
  intro n ω hb
  have hg : 0 ≤ gauge d R (eig ω) m :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)
  have hv : 0 ≤ overhead R 0 ω :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)
  have hq (z : ℂ) (hz : ‖z‖ ≤ R) : ‖q (eig ω) z‖ ≤ B := by
    have h := error_le 0 ω hz
    simp only [low,range_zero,sum_empty,sub_zero,EigenChar.product] at h
    exact h.trans ((le_add_of_nonneg_right hg).trans hb)
  obtain ⟨hi,hs⟩ := hm n (eig ω) hq ((le_add_of_nonneg_left hv).trans hb)
  exact EigenChar.at_most_one n ω hr _ _ (diff_exp d (eig ω) m)
    (by intro z; rw [EigenChar.product]; rfl) hi hs

private def weight (d R C : ℝ) (a k : ℕ) :=
  C * ((k:ℝ)+1)^a * (Real.sqrt d * R)^(k+1)

private theorem weight_sum (hR : 0 < R) (hs : Real.sqrt d * R < 1) (C : ℝ) (a : ℕ) :
    Summable (weight d R C a) := by
  have h : ‖Real.sqrt d*R‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hs
  have h0 := summable_pow_mul_geometric_of_norm_lt_one a h
  refine ((summable_nat_add_iff 1).mpr (h0.mul_left C)).congr ?_
  intro k
  simp [weight, mul_assoc]

private theorem expected_gauge (hR : 0 < R) (hs : Real.sqrt d * R < 1)
    (hC : 0 < C)
    (h : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
        C*((k:ℝ)+1)^a*(Real.sqrt d)^(k+1)) (m : ℕ) :
    ∀ᶠ n in atTop, (∫ ω, gauge d R (eig ω) m ∂law d n) ≤ ∑' k, weight d R C a k := by
  have hv : ∀ᶠ n in atTop, ∀ k ∈ range m,
      (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
        C*((k:ℝ)+1)^a*(Real.sqrt d)^(k+1) :=
    (eventually_all_finset _).mpr fun k _ => h k
  filter_upwards [hv] with n hn
  unfold EdgeSeries.gauge
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine le_trans ?_ ((weight_sum hR hs C a).sum_le_tsum (range m) fun _ _ => by
    dsimp [weight]; positivity)
  apply sum_le_sum
  intro k hk
  simp only [power, EigenChar.powers, integral_mul_const,weight,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hn k hk) (by positivity)

private theorem upper_at (hd : 0 < d) (hr : 0 < r) (h1 : 1 < d*r)
    (hR : r < R) (hs : Real.sqrt d * R < 1) (hC : 0 < C)
    (h : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
        C*((k:ℝ)+1)^a*(Real.sqrt d)^(k+1)) :
    Tendsto (fun n => law d n {ω | 1/r < radius ω 1}) atTop (𝓝 0) := by
  have hp := hr.trans hR
  let K := (∑' k, envelope d R (k+0)) + ∑' k, weight d R C a k
  have hlim : Tendsto (fun B : ℝ => ENNReal.ofReal (K/B)) atTop (𝓝 0) := by
    have ht : Tendsto (fun B : ℝ => K/B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  rw [tendsto_order]
  refine ⟨fun b hb => False.elim ((not_lt_of_ge zero_le) hb), ?_⟩
  intro b hb
  obtain ⟨B,hB,hb'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hb)).exists
  obtain ⟨m,hm⟩ := (exclusion hd hr h1 hR B).exists
  filter_upwards [expected_gauge hp hs hC h m] with n hn
  have hE : (∫ ω, budget d R m ω ∂law d n) ≤ K := by
    unfold budget
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    exact add_le_add (expected_overhead hd hp.le hs 0 n) hn
  have hnn : 0 ≤ᵐ[law d n] budget d R m :=
    Eventually.of_forall fun _ => add_nonneg
      (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
      (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
  have ht : (law d n).real {ω | B ≤ budget d R m ω} ≤ K/B := by
    rw [le_div_iff₀ hB,mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg hnn Integrable.of_finite B).trans hE
  apply lt_of_le_of_lt _ hb'
  apply le_trans _ (show law d n {ω | B ≤ budget d R m ω} ≤ _ from by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using ENNReal.ofReal_le_ofReal ht)
  apply measure_mono
  intro ω hω
  exact (le_of_not_gt fun hbad => (not_lt_of_ge (hm n ω hbad.le)) hω)

/-- The fixed-k input has polynomial loss in k but requires no uniformity
of the threshold n₀(k) and no joint distributional convergence. -/
theorem of_power_estimate (hd : 1 < d)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ ω, ‖((matrix ω)^(k+1)).trace - (d:ℂ)^(k+1)‖ ∂law d n) ≤
        C*((k:ℝ)+1)^a*(Real.sqrt d)^(k+1)) : Upper d := by
  obtain ⟨C,hC,a,ha⟩ := h
  intro ε hε
  have hp := zero_lt_one.trans hd
  have hs := Real.sqrt_pos.mpr hp
  have hsd : Real.sqrt d < d := by
    nlinarith [Real.sq_sqrt hp.le]
  have hx : max (1/d) (1/(Real.sqrt d + ε)) < 1/Real.sqrt d :=
    max_lt (one_div_lt_one_div_of_lt hs hsd)
      (one_div_lt_one_div_of_lt hs (lt_add_of_pos_right _ hε))
  obtain ⟨r,hr,hr'⟩ := exists_between hx
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  have h1 := (lt_div_iff₀ hs).mp hR'
  have h2 := (div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt hr)
  have h3 := (div_lt_iff₀ (add_pos hs hε)).mp ((le_max_right _ _).trans_lt hr)
  have hr0 := (div_pos zero_lt_one hp).trans ((le_max_left _ _).trans_lt hr)
  have h4 : 1/r ≤ Real.sqrt d + ε := (div_le_iff₀ hr0).mpr (by rw [mul_comm] at h3; exact h3.le)
  have hu := upper_at hp hr0 (by rwa [mul_comm]) hR (by rwa [mul_comm]) hC ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
    (fun _ => measure_mono fun _ he => h4.trans_lt he)

end
end SpectralEdge.EdgeUpper
