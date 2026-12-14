module

public import InitialPhase

/-! ## A uniform lower bound on the regularized potential

Compare any direction to the favorable one by integrating the
difference of radial derivatives. The single random quantity
`Prune.mean` controls every induced block of size at least n/2.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Initialization
open Bernoulli Prune Matrix BlockGreen ModelMoment Filter Topology MeasureTheory

variable {n m : ℕ} {η r d : ℝ} {w v z : ℂ}

theorem shifted_induced (ω : Ω n) (e : Fin m ↪ Fin n) (z : ℂ) :
    shifted z (induced ω e) = (shifted z ω).submatrix e e := by
  ext i j
  simp only [shifted, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply,
    Matrix.one_apply, e.injective.eq_iff]
  rfl

theorem phase_deriv (he : 0 < η) (hr : 0 < r) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (ω : Ω n) (e : Fin m ↪ Fin n) (hn : 0 < n) (hm : n ≤ 2*m) :
    |radial (matrix (induced ω e)) w η r - radial (matrix (induced ω e)) v η r| ≤
      2 * mean η ω := by
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h (i : Fin m) (_ : i ∈ Finset.univ) := osc_upper (ω := ω) he e i hr hw hv
  have hs : ∑ i, osc η (e i) ω ≤ ∑ j, osc η j ω := by
    rw [← Finset.sum_map Finset.univ e (fun i => osc η i ω)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => osc_nonneg he i ω)
  rw [radial_average _ _ _ he, radial_average _ _ _ he, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hm']
  apply (div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans hs)) hm'.le).trans
  unfold mean
  rw [← mul_div_assoc,div_le_div_iff₀ hm' hn']
  have hn'' : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left hn''
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => osc_nonneg he i ω)]

theorem phase_control (he : 0 < η) (hr : 0 < r) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (ω : Ω n) (e : Fin m ↪ Fin n) (hn : 0 < n) (hm : n ≤ 2*m) :
    Jacobi.potential (shifted ((r:ℂ)*w) (induced ω e)) η -
      Jacobi.potential (shifted ((r:ℂ)*v) (induced ω e)) η ≤ 2 * mean η ω * r := by
  let f (t : ℝ) := Jacobi.potential (shifted ((t:ℂ)*w) (induced ω e)) η -
    Jacobi.potential (shifted ((t:ℂ)*v) (induced ω e)) η
  let g (t : ℝ) := radial (matrix (induced ω e)) w η t - radial (matrix (induced ω e)) v η t
  have hg (t) : HasDerivAt f (g t) t :=
    (radial_hasDerivAt _ w t he).sub (radial_hasDerivAt _ v t he)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f g hr
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  rw [show f 0 = 0 by simp [f], sub_zero,sub_zero] at h
  exact (div_le_iff₀ hr).mp (h.symm.le.trans ((le_abs_self _).trans
    (phase_deriv he ht.1 hw hv ω e hn hm)))

theorem uniform (he : 0 < η) (hz : z ≠ 0) (ω : Ω n) (hn : 0 < n)
    (hs : mean η ω ≤ 1/(2*‖z‖)) (e : Fin m ↪ Fin n) (hm : n ≤ 2*m) :
    Real.log ‖z‖ - 1 ≤ Jacobi.potential ((shifted z ω).submatrix e e) η := by
  have hp := norm_pos_iff.mpr hz
  let v := z / (‖z‖:ℂ)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_self hp.ne']
  have hv' : (‖z‖:ℂ)*v = z := mul_div_cancel₀ _ (by exact_mod_cast hp.ne')
  obtain ⟨w,hw,hl⟩ := phase_potential (matrix (induced ω e)) (by omega) hp η
  have h := phase_control he hp hw hv ω e hn hm
  rw [hv',shifted_induced ω e z] at h
  change Real.log ‖z‖ ≤ Jacobi.potential (shifted ((‖z‖:ℂ)*w) (induced ω e)) η at hl
  linarith only [hl,h,(le_div_iff₀ (by positivity : 0 < 2*‖z‖)).mp hs]

theorem uniform_probability (hd : 1 < d) (he : 0 < η) (hz : z ≠ 0) :
    Tendsto (fun n => law d n {ω | ¬∀ m : ℕ, n ≤ 2*m → ∀ e : Fin m ↪ Fin n,
      Real.log ‖z‖ - 1 ≤ Jacobi.potential ((shifted z ω).submatrix e e) η})
      atTop (𝓝 0) := by
  have hp := norm_pos_iff.mpr hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mean_probability hd he (show 0 < 1/(2*‖z‖) by positivity))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact measure_mono fun ω hω => lt_of_not_ge fun h => hω (fun _ hm e => uniform he hz ω hn h e hm)

end SpectralEdge.Initialization
end
