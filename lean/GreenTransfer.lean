module

public import TestTransfer
public import NeighborhoodUnique

/-! # The resolvent observable under fixed-depth local convergence -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open MeasureTheory Filter Topology TreeSpace MeanGreen CouplingLimit LocalTests

variable {d r η : ℝ} {w : ℂ}

def localTest (d : ℝ) (hpos : ∀ m τ, 0 < (law d).real (cylinder m τ))
    (m n : ℕ) (i : Fin n) : Test (Bernoulli.law d n) (law d) where
  C := cylinder m
  E := finiteEvent m i
  meas := cylinder_meas m
  pos := hpos m
  sameC _ _ := cylinder_eq
  sameE _ _ := finiteEvent_eq i
  disjoint _ _ := finiteEvent_disjoint i

/-- Both approximations use the very same finite tree up to the exposed
boundary. No moment or uniform bound on the local error is required. -/
theorem local_trace (hd : 1 < d) (hr : 0 < r) (he : 0 < η) (hw : ‖w‖ = 1)
    (hpos : ∀ m τ, 0 < (law d).real (cylinder m τ))
    (heq : ∀ m n (i j : Fin n) τ, (Bernoulli.law d n).real (finiteEvent m i τ) =
       (Bernoulli.law d n).real (finiteEvent m j τ))
    (hlim : ∀ m τ, Tendsto (fun n => (Bernoulli.law d (n+1)).real
      (finiteEvent m 0 τ)) atTop (𝓝 ((law d).real (cylinder m τ))))
    {err : ℕ → Ω → ℝ} (hmeas : ∀ m, Measurable (err m))
    (hzero : ∀ᵐ τ ∂law d, Tendsto (fun m => err m τ) atTop (𝓝 0))
    (hbound : ∀ m n (i : Fin n) ω τ ℓ, Match m i ω τ ℓ →
      |BlockGreen.paired (Bernoulli.matrix ω) w η r i - finitePair r η m τ| ≤ err m τ) :
    Tendsto (fun n => drv d η w n r) atTop (𝓝 (regular d r η / r)) := by
  let A := localTest d hpos
  have hu (m n) (i j : Fin n) : (A m n i).mass = (A m n j).mass := by
    funext τ
    simp only [Test.mass, Test.den, A, localTest, heq m n i j]
  have hcap (m τ) : Tendsto (fun n => (A m (n+1) 0).mass τ) atTop (𝓝 1) := by
    have hp := hpos m τ
    have h := (hlim m τ).div (tendsto_const_nhds.max (hlim m τ))
      (show max ((law d).real (cylinder m τ)) ((law d).real (cylinder m τ)) ≠ 0 by
        rw [max_self]; exact hp.ne')
    rw [max_self, div_self hp.ne'] at h
    exact h
  let B := 1/η + 1/r
  have bx (n : ℕ) (i : Fin n) (ω : Bernoulli.Ω n) :
      |BlockGreen.paired (Bernoulli.matrix ω) w η r i| ≤ B :=
    (BlockGreen.paired_bound _ hw he r i).trans (le_add_of_nonneg_right (by positivity))
  have hy : Measurable (treePaired r η) := by
    have hu := branchSum_meas (limit_meas r η) η false
    have hv := branchSum_meas (limit_meas r η) η true
    exact (measurable_const.div (measurable_const.add (hu.mul hv))).div_const _
  have by' (τ : Ω) : |treePaired r η τ| ≤ B := by
    have hp (b) := he.trans_le (branchSum_lower (fun ω => (limit_bounds hr he ω).1) η b τ)
    rw [treePaired, abs_of_pos (div_pos (Star.pair_pos hr (hp false) (hp true)) hr)]
    exact (div_le_div_of_nonneg_right (Star.pair_lt hr (hp false) (hp true)).le hr.le).trans
      (le_add_of_nonneg_left (by positivity))
  have iy : Integrable (treePaired r η) (law d) :=
    (integrable_const B).mono' hy.aestronglyMeasurable (Eventually.of_forall fun τ => by' τ)
  let e := fun m τ => err m τ + |finitePair r η m τ - treePaired r η τ|
  have hem (m) : Measurable (e m) := (hmeas m).add ((finite_meas r η m).sub hy).norm
  have hez : ∀ᵐ τ ∂law d, Tendsto (fun m => e m τ) atTop (𝓝 0) := by
    filter_upwards [hzero,finite_limit hd hr he] with τ hz hτ
    simpa only [sub_self, abs_zero, add_zero] using
      hz.add (hτ.sub (tendsto_const_nhds (x := treePaired r η τ))).abs
  have htest (m n) (i : Fin n) τ ω (h : ω ∈ (A m n i).E τ) :
      |BlockGreen.paired (Bernoulli.matrix ω) w η r i - treePaired r η τ| ≤ e m τ := by
    obtain ⟨ℓ, hm, _⟩ := (show ω ∈ finiteEvent m i τ from h)
    exact (abs_sub_le _ (finitePair r η m τ) _).trans
      (add_le_add (hbound _ _ _ _ _ ℓ hm) le_rfl)
  have h := transfer A hu hcap (X := fun _ i ω =>
    BlockGreen.paired (Bernoulli.matrix ω) w η r i)
    (by unfold B; positivity : 0 ≤ B) bx by' iy hem hez htest
  simp only [treePaired, integral_div] at h
  simp only [drv, BlockGreen.radial_average _ _ _ he, integral_div, regular]
  exact h

end SpectralEdge.Neighborhood
end
