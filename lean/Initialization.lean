module

public import InitialPotential
public import SVSlide
public import BitVariance

/-! ## Energy bounds for the full shifted matrix and its principal blocks -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Initialization
open Matrix Finset Filter Topology MeasureTheory Bernoulli ModelMoment SingularUpdate
open scoped ENNReal

variable {n m : ℕ} {z : ℂ} {d : ℝ}

theorem hs2_rows (M : Mat n n) : hs2 M = ∑ i, energy (M i) := by
  rw [hs2,sum_comm]
  simp only [Complex.sq_norm,energy]

theorem induced_energy (M : Mat n n) (e : Fin m ↪ Fin n) :
    (∑ i, energy (M.submatrix e e i)) ≤ ∑ i, energy (M i) := by
  have h (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) : (∑ i, f (e i)) ≤ ∑ j, f j := by
    rw [← sum_map univ e f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf _)
  apply le_trans _ (h (fun i => energy (M i)) (fun _ => energy_nonneg _))
  exact sum_le_sum fun i _ => h (fun j => Complex.normSq (M (e i) j)) (fun _ =>
    Complex.normSq_nonneg _)

private theorem flip : BitAverage.Flip 1 (fun ω : Ω n => hs2 (matrix ω)) := by
  intro p ω σ h
  obtain ⟨i,j⟩ := p
  have hz (x y : Fin n) (hxy : (x,y) ≠ (i,j)) :
      ‖matrix ω x y‖^2 - ‖matrix σ x y‖^2 = 0 := by simp [matrix, h _ hxy]
  change |hs2 (matrix ω) - hs2 (matrix σ)| ≤ 1
  unfold hs2
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_eq_single j]
  · rw [sum_eq_single i]
    · unfold matrix
      split_ifs <;> norm_num
    · exact fun x _ hx => hz _ _ (fun h => hx (Prod.mk.inj h).1)
    · simp
  · exact fun y _ hy => sum_eq_zero fun x _ => hz _ _ (fun h => hy (Prod.mk.inj h).2)
  · simp

private theorem tail (hd : 0 < d) (hn : d ≤ n) :
    (law d n).real {ω | 2*d*n < hs2 (matrix ω)} ≤ 1/d/n := by
  have hp : (0:ℝ) < n := hd.trans_le hn
  have hv := BitAverage.variance d (flip (n := n))
  rw [hs2_unclipped hd.le hn (by exact_mod_cast hp),prob_eq hd.le hn (by exact_mod_cast hp)] at hv
  have hm := (mul_meas_ge_le_integral_of_nonneg (μ := law d n)
    (f := fun ω => (hs2 (matrix ω) - n*d)^2)
    (Eventually.of_forall fun _ => sq_nonneg _) Integrable.of_finite ((n*d)^2)).trans hv
  apply le_trans (measureReal_mono (μ := law d n)
    (show {ω | 2*d*n < hs2 (matrix ω)} ⊆ {ω | (n*d)^2 ≤ (hs2 (matrix ω) - n*d)^2} from ?_))
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hp hd))
    exact hm.trans_eq (by field_simp)
  intro ω h
  exact pow_le_pow_left₀ (mul_nonneg hp.le hd.le)
    (by linarith [show 2*d*n < hs2 (matrix ω) from h]) 2

theorem energy_limit (hd : 1 < d) (z : ℂ) :
    Tendsto (fun n => law d n {ω |
      (4*d + 2*‖z‖^2)*n < ∑ i, energy (shifted z ω i)}) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (1/d)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn
  apply le_trans (measure_mono (show {ω : Ω n | (4*d + 2*‖z‖^2)*n < ∑ i, energy (shifted z ω i)}
    ⊆ {ω | 2*d*n < hs2 (matrix ω)} from ?_))
  · simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (tail (zero_lt_one.trans hd) hn)
  intro ω h
  have he := hs2_sub (matrix ω) (z • 1)
  rw [hs2_scalar, ← shifted, hs2_rows] at he
  change 2*d*n < hs2 (matrix ω)
  linarith only [he,show (4*d + 2*‖z‖^2)*n < ∑ i, energy (shifted z ω i) from h]

end SpectralEdge.Initialization
end

/-! ## From one regularized lower bound to a window of positive width -/
noncomputable section
namespace SpectralEdge.Initialization
open Matrix Finset SingularUpdate

variable {m n r w : ℕ} {R B γ C ε : ℝ}

def scale (R : ℝ) := Real.exp (-(R+1))

theorem scale_pos (R : ℝ) : 0 < scale R := Real.exp_pos _

private theorem regular_upper (hR : 0 ≤ R) (t : ℝ) :
    Regularized.value (scale R) t ≤ t^2 := by
  have he := scale_pos R
  have he' : scale R ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs := Real.log_le_sub_one_of_pos (show 0 < t^2 + scale R ^2 by positivity)
  rw [Regularized.value]
  nlinarith [sq_nonneg t]

private theorem regular_small (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ scale R) :
    Regularized.value (scale R) t ≤ -R := by
  have he := scale_pos R
  have hh := Real.log_le_log (show 0 < t^2 + scale R ^2 by positivity)
    (show t^2 + scale R ^2 ≤ 2 * scale R ^2 by nlinarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,scale,Real.log_exp] at hh
  unfold Regularized.value scale
  push_cast at hh
  linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem sum_bound (M : Mat m m) (hr : r ≤ m) (hR : 0 ≤ R)
    (hsmall : ∀ i : ℕ, m-r ≤ i → i < m → singular M i ≤ scale R) :
    Jacobi.potential M (scale R) * m ≤ ∑ i, energy (M i) - r * R := by
  by_cases hm : m = 0
  · subst m
    simp [show r = 0 by omega]
  have he (i : ℕ) (hi : i ∈ range m) :
      Regularized.value (scale R) (singular M i) ≤
        singular M i ^ 2 - (if m-r ≤ i then R else 0) := by
    split
    next h =>
      linarith only [regular_small (singular M i) (singular_nonneg _ _)
        (hsmall i h (mem_range.mp hi)),sq_nonneg (singular M i)]
    next h => simpa using regular_upper hR (singular M i)
  have hs := Finset.sum_le_sum he
  rw [sum_sub_distrib, ← sum_filter] at hs
  have hset : (range m).filter (fun i => m-r ≤ i) = Ico (m-r) m := by
    ext i
    simp [and_comm]
  rw [hset, sum_const, Nat.card_Ico, Nat.sub_sub_self hr,nsmul_eq_mul,
    ← Fin.sum_univ_eq_sum_range (fun i => Regularized.value (scale R) (singular M i)) m,
    ← Fin.sum_univ_eq_sum_range (fun i => singular M i ^ 2) m] at hs
  rw [Jacobi.potential,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
    SingularUpdate.singular_sum]
  simpa only [singular_fin,sv_square] using hs

theorem interior (M : Mat m m) (hn : 0 < n) (hm : m ≤ n) (hr : r ≤ m)
    (hγ : γ * n ≤ (r:ℝ)) (hR : 0 ≤ R) (hC : 0 ≤ C) (hc : B+C < γ*R)
    (he : ∑ i, energy (M i) ≤ B*n)
    (hl : -C ≤ Jacobi.potential M (scale R)) {i : ℕ} (hi : i < m-r) :
    scale R < singular M i := by
  by_contra! h
  have hs := sum_bound M hr hR (fun j hj _ =>
    (singular_antitone M (hi.le.trans hj)).trans h)
  have h₁ := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_right hγ hR
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (m:ℝ) ≤ n) hC
  have h₄ := mul_lt_mul_of_pos_right hc (show (0:ℝ) < n by positivity)
  linarith only [hs,h₁,h₂,h₃,h₄,he]

theorem window_control (M : Mat m m) (hr : r+w ≤ m) (hR : 0 ≤ R)
    (hp : ∀ i : ℕ, i < m-r → scale R < singular M i)
    (hw : (w:ℝ) ≤ ε/(R+1)*n) :
    0 < active M w r ∧ cost M w r ≤ ε*n := by
  have ha : 0 < active M w r :=
    (window_pos_iff _ _ _).mpr fun _ hi => (scale_pos _).trans (hp _ (mem_Ico.mp hi).2)
  refine ⟨ha,?_⟩
  rw [cost_eq M ha]
  apply le_trans (b := ∑ _i ∈ Ico (m-r-w) (m-r), (R+1))
  · apply Finset.sum_le_sum
    intro i hi
    have h := Real.log_le_log (scale_pos R) (hp i (mem_Ico.mp hi).2).le
    rw [scale,Real.log_exp] at h
    linarith
  rw [sum_const,Nat.card_Ico,Nat.sub_sub_self (show w ≤ m-r by omega),nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ R+1)).trans_eq
    (by rw [mul_right_comm,div_mul_cancel₀ _ (by positivity : R+1 ≠ 0)])

end SpectralEdge.Initialization
end

/-! ## Initialization for every large principal block at once

The two high-probability requirements concern the original matrix:
bounded Frobenius energy and small angular oscillation of the pruned
resolvents. The initial block may be selected after viewing the data.
-/
noncomputable section
namespace SpectralEdge.Initialization
open Matrix Finset Filter Topology MeasureTheory Bernoulli ModelMoment SingularUpdate

variable {n : ℕ} {z : ℂ} {d γ ε : ℝ}

def Good (d : ℝ) (z : ℂ) (γ ε a : ℝ) (ω : Ω n) : Prop :=
  (∑ i, energy (shifted z ω i)) ≤ (4*d + 2*‖z‖^2)*n ∧
    ∀ m : ℕ, n ≤ 2*m → ∀ e : Fin m ↪ Fin n, ∀ r w : ℕ,
      γ*n ≤ (r:ℝ) → r+w ≤ m → (w:ℝ) ≤ a*n →
      0 < active ((shifted z ω).submatrix e e) w r ∧
        cost ((shifted z ω).submatrix e e) w r ≤ ε*n

theorem ready (hd : 1 < d) (hz : z ≠ 0) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n => law d n {ω | ¬Good d z γ ε a ω}) atTop (𝓝 0) := by
  let B := 4*d + 2*‖z‖^2
  let C := 1 + |Real.log ‖z‖|
  let R := (B+C+1)/γ
  have hB : 0 < B := by unfold B; have hd' := zero_lt_one.trans hd; positivity
  have hC : 0 < C := by unfold C; positivity
  have hR : 0 < R := by unfold R; positivity
  have hc : B+C < γ*R := by
    rw [show R = (B+C+1)/γ from rfl,mul_div_cancel₀ _ hγ.ne']
    linarith
  refine ⟨ε/(R+1),by positivity,?_⟩
  have hu := (energy_limit hd z).add (uniform_probability hd (scale_pos R) hz)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hbad
  by_contra hneg
  obtain ⟨he,hu'⟩ := not_or.mp hneg
  have he' : (∑ i, energy (shifted z ω i)) ≤ B*n := le_of_not_gt he
  have hu'' : ∀ m : ℕ, n ≤ 2*m → ∀ e : Fin m ↪ Fin n,
      Real.log ‖z‖ - 1 ≤ Jacobi.potential ((shifted z ω).submatrix e e) (scale R) :=
    not_not.mp hu'
  apply hbad
  refine ⟨he',?_⟩
  intro m hm e r w hr hrw hw
  have hm' : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hl : -C ≤ Jacobi.potential ((shifted z ω).submatrix e e) (scale R) := by
    apply le_trans _ (hu'' m hm e)
    unfold C
    linarith only [neg_le_abs (Real.log ‖z‖)]
  apply window_control _ hrw hR.le _ hw
  exact fun _ hi => interior _ hn hm' (by omega) hr hR.le hC.le hc
    ((induced_energy _ e).trans he') hl hi

end SpectralEdge.Initialization
end
