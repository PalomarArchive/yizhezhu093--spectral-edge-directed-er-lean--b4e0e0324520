module

public import PositiveTrace

/-! ## The finite-depth observable

The only tree quantities on the finite side of the matching test are
ordinary finite sums of positive real numbers. Their limit, including
the mean and the passage from positive to all rays, is a theorem.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.CouplingLimit
open MeasureTheory Filter Topology TreeSpace MeanGreen

variable {d r η : ℝ} {w : ℂ}

def finitePair (r η : ℝ) (m : ℕ) (τ : TreeSpace.Ω) :=
  Star.pair r (branchSum η (iter r η m) false τ)
    (branchSum η (iter r η m) true τ) / r

theorem finite_meas (r η : ℝ) (m : ℕ) : Measurable (finitePair r η m) := by
  have hf := branchSum_meas (iter_meas r η m) η false
  have ht := branchSum_meas (iter_meas r η m) η true
  exact (measurable_const.div (measurable_const.add (hf.mul ht))).div_const _

theorem finite_limit (hd : 1 < d) (hr : 0 < r) (he : 0 < η) :
    ∀ᵐ τ ∂TreeSpace.law d,
      Tendsto (fun m => finitePair r η m τ) atTop (𝓝 (treePaired r η τ)) := by
  filter_upwards [good_ae hd] with τ hτ
  obtain ⟨K,hK,h⟩ := hτ
  have hf := branchSum_tendsto hr he hK h false
  have ht := branchSum_tendsto hr he hK h true
  have hp (b : Bool) : 0 < branchSum η (limit r η) b τ :=
    he.trans_le (branchSum_lower (fun t => (limit_bounds hr he t).1) η b τ)
  have hk := add_pos (sq_pos_of_pos hr) (mul_pos (hp false) (hp true))
  exact (tendsto_const_nhds.div ((hf.mul ht).const_add (r^2)) hk.ne').div_const r

theorem from_finite (hd : 1 < d) (hr : 0 < r) (hη : 0 < η) (hw : ‖w‖ = 1)
    {Rel : ℕ → ∀ n, Fin n → Bernoulli.Ω n → TreeSpace.Ω → Prop}
    (L : ∀ m n i, Link (Bernoulli.law d n) (TreeSpace.law d) (Rel m n i))
    (hbad : ∀ m, Tendsto (fun n => (∑ i, (L m n i).failure) / n) atTop (𝓝 0))
    {e : ℕ → TreeSpace.Ω → ℝ} (he : ∀ m, Measurable (e m))
    (hz : ∀ᵐ τ ∂TreeSpace.law d, Tendsto (fun m => e m τ) atTop (𝓝 0))
    (hb : ∀ m n i ω τ, Rel m n i ω τ →
      |BlockGreen.paired (Bernoulli.matrix ω) w η r i - finitePair r η m τ| ≤ e m τ) :
    Tendsto (fun n => drv d η w n r) atTop (𝓝 (regular d r η / r)) := by
  have hmeas : Measurable (treePaired r η) := by
    have hf := branchSum_meas (limit_meas r η) η false
    have ht := branchSum_meas (limit_meas r η) η true
    exact (measurable_const.div (measurable_const.add (hf.mul ht))).div_const _
  apply paired_trace hd hr hη hw L hbad (e := fun m τ =>
    e m τ + |finitePair r η m τ - treePaired r η τ|)
  · exact fun m => (he m).add ((finite_meas r η m).sub hmeas).norm
  · filter_upwards [hz,finite_limit hd hr hη] with τ hzτ hτ
    simpa only [sub_self, abs_zero, add_zero] using
      hzτ.add (hτ.sub (tendsto_const_nhds (x := treePaired r η τ))).abs
  · intro m n i ω τ h
    exact (abs_sub_le _ (finitePair r η m τ) _).trans
      (add_le_add (hb m n i ω τ h) le_rfl)

end SpectralEdge.CouplingLimit
end
