module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
## Logarithmic secants

Let x ∂ₓf(x,η) be nondecreasing in x for each positive regularization η.
If the potentials converge to C + k log x on a dense set, then the scaled
derivatives converge to k everywhere in the interval. No differentiability
of the limiting potential or uniform convergence is assumed.
-/

@[expose] public section

namespace SpectralEdge.Secant
open Filter Topology Set

variable {a b C k : ℝ} {f g : ℝ → ℝ → ℝ}

/-- Applying Cauchy's mean value theorem with log as the second function
realizes a logarithmic secant as an interior value of the scaled derivative. -/
theorem intermediate {F G : ℝ → ℝ} {y z : ℝ} (hy : 0 < y) (hyz : y < z)
    (hd : ∀ x ∈ Icc y z, HasDerivAt F (G x / x) x) :
    ∃ c ∈ Ioo y z, (F z - F y) / (Real.log z - Real.log y) = G c := by
  have hp (x : ℝ) (hx : x ∈ Icc y z) : 0 < x := hy.trans_le hx.1
  have hF : ContinuousOn F (Icc y z) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hl : ContinuousOn Real.log (Icc y z) :=
    fun x hx => (Real.continuousAt_log (hp x hx).ne').continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun t => G t / t) hyz hF
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) Real.log (fun t => t⁻¹) hl
    (fun x hx => Real.hasDerivAt_log (hy.trans hx.1).ne')
  have hlog := sub_pos.mpr (Real.log_lt_log hy hyz)
  have hc' := (hy.trans hc.1).ne'
  refine ⟨c, hc, (div_eq_iff hlog.ne').mpr ?_⟩
  rw [div_eq_mul_inv, ← mul_assoc] at he
  rw [mul_comm]
  exact (mul_right_cancel₀ (inv_ne_zero hc') he).symm

/-- There are two distinct points of convergence strictly inside any
open subinterval, even when one endpoint is a or b. -/
private theorem two_points
    (hs : ∀ y z, a < y → y < z → z < b → ∃ r ∈ Ioo y z,
      Tendsto (f r) (𝓝[>] 0) (𝓝 (C + k * Real.log r)))
    {l u : ℝ} (hl : a ≤ l) (hlu : l < u) (hu : u ≤ b) :
    ∃ y z, l < y ∧ y < z ∧ z < u ∧
      Tendsto (f y) (𝓝[>] 0) (𝓝 (C + k * Real.log y)) ∧
      Tendsto (f z) (𝓝[>] 0) (𝓝 (C + k * Real.log z)) := by
  obtain ⟨m, hm, hm'⟩ := exists_between hlu
  obtain ⟨l', hl', hlm⟩ := exists_between hm
  obtain ⟨u', hmu, hu'⟩ := exists_between hm'
  obtain ⟨y, hy, ty⟩ := hs l' m (hl.trans_lt hl') hlm (hm'.trans_le hu)
  obtain ⟨z, hz, tz⟩ := hs m u' (hl.trans_lt hm) hmu (hu'.trans_le hu)
  exact ⟨y, z, hl'.trans hy.1, hy.2.trans hz.1, hz.2.trans hu', ty, tz⟩

private theorem slope_limit {y z : ℝ} (hy : 0 < y) (hyz : y < z)
    (ty : Tendsto (f y) (𝓝[>] 0) (𝓝 (C + k * Real.log y)))
    (tz : Tendsto (f z) (𝓝[>] 0) (𝓝 (C + k * Real.log z))) :
    Tendsto (fun η => (f z η - f y η) / (Real.log z - Real.log y)) (𝓝[>] 0) (𝓝 k) := by
  have he : (C + k * Real.log z - (C + k * Real.log y)) /
      (Real.log z - Real.log y) = k :=
    (div_eq_iff (sub_pos.mpr (Real.log_lt_log hy hyz)).ne').mpr (by ring)
  simpa only [he] using (tz.sub ty).div_const (Real.log z - Real.log y)

/-- Squeeze g(x,η) between fixed logarithmic secants on the left and
right of x. Only the four chosen endpoints need to converge. -/
theorem limit (ha : 0 < a)
    (hd : ∀ η, 0 < η → ∀ x ∈ Ioo a b, HasDerivAt (fun y => f y η) (g x η / x) x)
    (hm : ∀ η, 0 < η → MonotoneOn (fun y => g y η) (Ioo a b))
    (hs : ∀ y z, a < y → y < z → z < b → ∃ r ∈ Ioo y z,
      Tendsto (f r) (𝓝[>] 0) (𝓝 (C + k * Real.log r)))
    {x : ℝ} (hx : x ∈ Ioo a b) : Tendsto (g x) (𝓝[>] 0) (𝓝 k) := by
  obtain ⟨y, z, hy, hyz, hz, ty, tz⟩ := two_points hs le_rfl hx.1 hx.2.le
  obtain ⟨u, v, hu, huv, hv, tu, tv⟩ := two_points hs hx.1.le hx.2 le_rfl
  have py := ha.trans hy
  have pu := (ha.trans hx.1).trans hu
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (slope_limit py hyz ty tz) (slope_limit pu huv tu tv) ?_ ?_
  · filter_upwards [hp] with η he
    have hsub : Icc y z ⊆ Ioo a b := fun _ ht =>
      ⟨hy.trans_le ht.1, ht.2.trans_lt (hz.trans hx.2)⟩
    obtain ⟨c, hc, h⟩ := intermediate (G := fun t => g t η) py hyz
      (fun t ht => hd η he t (hsub ht))
    rw [h]
    exact hm η he (hsub (Ioo_subset_Icc_self hc)) hx (hc.2.trans hz).le
  · filter_upwards [hp] with η he
    have hsub : Icc u v ⊆ Ioo a b := fun _ ht =>
      ⟨(hx.1.trans hu).trans_le ht.1, ht.2.trans_lt hv⟩
    obtain ⟨c, hc, h⟩ := intermediate (G := fun t => g t η) pu huv
      (fun t ht => hd η he t (hsub ht))
    rw [h]
    exact hm η he hx (hsub (Ioo_subset_Icc_self hc)) (hu.trans hc.1).le

end SpectralEdge.Secant
