module

public import Paper

/-!
## Outer containment from the scalar recursion

For s > d, the first-moment recursion is contractive. Consequently the
regularized radial deficit tends to zero at rate O(η²) at every fixed
exterior radius. This argument does not use any estimate on the eigenvalues
of finite matrices.
-/

@[expose] public section

namespace SpectralEdge.Paper
open MeasureTheory ProbabilityTheory Filter Topology Metric
noncomputable section

variable {d s η F r : ℝ}

/-- Since s X ≤ V and U and V have the same law, s E X ≤ E U.
The marked sum at exponent one gives E U ≤ η + d E X. -/
theorem exterior_sum (S : Moment.Samples d s η) (hd : 0 < d)
    (hs : d < s) (he : 0 < η) :
    (∫ ω, S.U ω ∂S.P) ≤ η * s / (s-d) := by
  have hs₀ := hd.trans hs
  obtain ⟨hi, hm⟩ := S.marked_sum hs₀ he one_pos
  simp only [Real.rpow_one, Moment.Samples.xMoment] at hi hm
  have hu : (∫ ω, S.U ω ∂S.P) ≤ η + d * (∫ ω, S.X ω ∂S.P) := by
    simp_rw [S.sum_U]
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl hm
  have hx : Integrable S.X S.P := by
    simpa only [Real.rpow_one] using S.x_int hs₀ he one_pos
  have hv := S.same.integrable_snd (Campbell.u_int S hs₀ he)
  have hsx : (fun ω => s * S.X ω) ≤ S.V := by
    intro ω
    change s * S.X ω ≤ S.V ω
    have hm := mul_nonneg (S.nonnegU ω) (S.nonnegV ω)
    have hv₀ := S.nonnegV ω
    rw [Moment.Samples.X, ← mul_div_assoc, div_le_iff₀ (add_pos_of_pos_of_nonneg hs₀ hm)]
    linarith only [mul_nonneg hv₀ hm]
  have h := integral_mono (hx.const_mul s) hv hsx
  rw [integral_const_mul, ← S.same.integral_eq] at h
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  linarith only [mul_le_mul_of_nonneg_left hu hs₀.le, mul_le_mul_of_nonneg_left h hd.le]

/-- The product of the two independent branch sums controls the deficit. -/
theorem exterior_gap {S : Moment.Samples d s η} (law : PoissonRoot S F)
    (hd : 0 < d) (hs : d < s) (he : 0 < η) :
    1 - F ≤ (η * s / (s-d))^2 / s := by
  have hs₀ := hd.trans hs
  have hu := Campbell.u_int S hs₀ he
  have hv := S.same.integrable_snd hu
  have hi := S.independent.integrable_mul hu hv
  have hprod := S.independent.integral_mul_eq_mul_integral
    hu.aestronglyMeasurable hv.aestronglyMeasurable
  rw [← S.same.integral_eq, ← sq] at hprod
  have hnn : 0 ≤ᵐ[S.P] (fun ω => Cavity.deficit s (S.U ω) (S.V ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hp := mul_nonneg (S.nonnegU ω) (S.nonnegV ω)
    exact div_nonneg hp (add_nonneg hs₀.le hp)
  have hpoint (ω) : Cavity.deficit s (S.U ω) (S.V ω) ≤ S.U ω * S.V ω / s := by
    have hp := mul_nonneg (S.nonnegU ω) (S.nonnegV ω)
    exact div_le_div_of_nonneg_left hp hs₀ (le_add_of_nonneg_right hp)
  have h := integral_mono_of_nonneg hnn (hi.div_const s) (Eventually.of_forall hpoint)
  rw [integral_div, hprod] at h
  refine (law.law hs₀).radial.le.trans (h.trans ?_)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (integral_nonneg S.nonnegU) (exterior_sum S hd hs he) 2) hs₀.le

/-- At every exterior continuity radius, the limiting exterior mass vanishes. -/
theorem exterior_limit {f : ℝ → ℝ} (A : AtRadius d r f)
    (hd : 0 < d) (hr : Real.sqrt d < r)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 F)) : 1 - F ≤ 0 := by
  have hs : d < r^2 := (Real.sqrt_lt hd.le ((Real.sqrt_nonneg _).trans_lt hr).le).mp hr
  have hη : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh : Tendsto (fun η : ℝ => (η * r^2 / (r^2-d))^2 / r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0)]
      using ((((hη.mul_const (r^2)).div_const (r^2-d)).pow 2).div_const (r^2))
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hf) hh ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  exact exterior_gap (A.law η he) hd hs he

/-- No point outside the disk can be in the support: put a continuity
radius between that point and the edge, then take a ball in the exterior. -/
theorem outer_from_recursion {μ : Measure ℂ} [IsProbabilityMeasure μ] {d : ℝ}
    (hd : 1 < d)
    (sums : ∀ r : ℝ, Real.sqrt d < r → ∃ f : ℝ → ℝ, Nonempty (AtRadius d r f) ∧
      (ContinuousAt (Radial.cdf μ) r → Tendsto f (𝓝[>] 0) (𝓝 (Radial.cdf μ r))))
    (z : ℂ) (hz : Radial.supported μ z) : ‖z‖ ≤ Real.sqrt d := by
  by_contra! hout
  obtain ⟨r, ⟨hr, hrz⟩, hc⟩ := Radial.regular_radius (μ := μ) hout
  obtain ⟨f, ⟨A⟩, hf⟩ := sums r hr
  have hm := exterior_limit A (zero_lt_one.trans hd) hr (hf hc)
  have hnull : μ (closedBall (0:ℂ) r)ᶜ = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [measureReal_compl measurableSet_closedBall, probReal_univ]
    exact le_antisymm hm (by
      rw [← probReal_univ (μ := μ)]
      exact sub_nonneg.mpr (measureReal_mono (Set.subset_univ _)))
  have hmem : z ∈ (closedBall (0:ℂ) r)ᶜ := by
    simpa only [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hrz
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl z hmem
  exact (hz ε hε).ne' (measure_mono_null hsub hnull)

end
end SpectralEdge.Paper
