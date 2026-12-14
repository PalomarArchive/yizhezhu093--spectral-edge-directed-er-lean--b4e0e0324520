module

public import PlantMerge

/-! # A linear number of successful selections with exponential probability -/

@[expose] public section

namespace SpectralEdge.Plant
open Bernoulli MeasureTheory Real Finset
noncomputable section

variable {n : ℕ}

private theorem paired (D : ℝ) (f : Fin n → Bool → Bool → ℝ) :
    (∫ t, ∏ i, f i (t (i,false)) (t (i,true)) ∂tags D n) =
    ∏ i, ∑ a, ∑ b, (coin D).real {a} * (coin D).real {b} * f i a b := by
  let g (i : Fin n) (s : Bool → Bool) := (∏ b, (coin D).real {s b}) * f i (s false) (s true)
  have he (i) : (∑ a, ∑ b, (coin D).real {a} * (coin D).real {b} * f i a b) =
      ∑ s, g i s := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ _ ?_
    intro s
    simp [g,mul_comm]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [he]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ ?_
  intro t
  rw [smul_eq_mul,tags_atom,Fintype.prod_prod_type]
  simp only [g,prod_mul_distrib]
  rfl

private theorem exp_bound : exp (-1) ≤ 2/5 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp (1/10)) 10
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h]

private theorem mgf (D : ℝ) (V : Finset (Fin n)) :
    (∫ t, exp (-(accepted V t).card : ℝ) ∂tags D n) ≤
      exp (-(3/5)*(chance D)^2 * V.card) := by
  let f (i : Fin n) (a b : Bool) :=
    if i ∈ V ∧ a = true ∧ b = true then exp (-1) else 1
  have he (t : Tag n) :
      exp (-(accepted V t).card : ℝ) = ∏ i, f i (t (i,false)) (t (i,true)) := by
    unfold f
    rw [← prod_filter,prod_const,← exp_nat_mul,
      show univ.filter (fun i => i ∈ V ∧ t (i,false) = true ∧ t (i,true) = true) =
        accepted V t by ext; simp [accepted]]
    congr 1
    ring
  simp_rw [he]
  rw [paired, mul_comm _ (V.card:ℝ),exp_nat_mul,← prod_const]
  let a := exp (-(3/5)*(chance D)^2)
  have hp i b c : 0 ≤ f i b c := by unfold f; split <;> positivity
  have hb (i : Fin n) : (∑ b, ∑ c, (coin D).real {b} * (coin D).real {c} * f i b c) ≤
      if i ∈ V then a else 1 := by
    by_cases hi : i ∈ V
    · simp [f,hi,coin_true,coin_false]
      refine le_trans ?_ (add_one_le_exp _)
      linarith only [mul_le_mul_of_nonneg_left exp_bound (sq_nonneg (chance D))]
    simp [f,hi,coin_true,coin_false]
    nlinarith
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (hp _ _ _))
    (fun i _ => hb i)).trans_eq ?_
  rw [← prod_filter,show univ.filter (fun i => i ∈ V) = V by ext; simp]

theorem shortage (D : ℝ) (V : Finset (Fin n)) :
    (tags D n).real {t | ((accepted V t).card : ℝ) < (chance D)^2 * V.card / 2} ≤
      exp (-(chance D)^2 * V.card / 10) := by
  let a := -(chance D)^2 * V.card / 2
  let Y := fun t => exp (-(accepted V t).card : ℝ)
  have hy : 0 ≤ᵐ[tags D n] Y := Filter.Eventually.of_forall fun _ => (exp_pos _).le
  have h := (mul_meas_ge_le_integral_of_nonneg hy Integrable.of_finite (exp a)).trans (mgf D V)
  apply le_of_mul_le_mul_left _ (exp_pos a)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (exp_pos a).le).trans (h.trans_eq ?_)
  · intro t ht
    change ((accepted V t).card : ℝ) < (chance D)^2 * V.card / 2 at ht
    apply exp_le_exp.mpr
    unfold a
    linarith only [ht]
  rw [← exp_add]
  congr 1
  unfold a
  ring

open Heavy in
theorem transfer {d D : ℝ} (A : Split d D n) (q : ℝ) (T V C : Finset (Fin n))
    (hd : Disjoint (V ∪ T) C) (E : Set (Ω n)) {N : ℕ}
    (hN : (N:ℝ) ≤ chance D ^ 2 * V.card / 2) {ε : ℝ} (he : 0 ≤ ε)
    (hg : ∀ tag, N ≤ (accepted V tag).card → ∀ base,
      (Measure.pi (rowLaw A q T tag)).real {g | merge C (V ∪ T) base g ∈ E} ≤ ε) :
    (fixed d q T).real E ≤ ε + exp (-(chance D)^2 * V.card / 10) := by
  classical
  let S := {t | ((accepted V t).card : ℝ) < (chance D)^2 * V.card / 2}
  let f := fun t => ε + S.indicator (1 : Tag n → ℝ) t
  have hf : (∫ t, f t ∂tags D n) ≤ ε + exp (-(chance D)^2 * V.card / 10) := by
    unfold f
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
      probReal_univ,one_smul,integral_indicator_one (Set.Finite.measurableSet
        (Set.toFinite S))]
    exact add_le_add le_rfl (shortage D V)
  rw [← merged A q T V C hd E]
  refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite ?_) hf
  intro t
  refine (integral_mono Integrable.of_finite (integrable_const (f t)) ?_).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])
  intro base
  by_cases ht : t ∈ S
  · unfold f
    rw [Set.indicator_of_mem ht,Pi.one_apply]
    exact (measureReal_mono (Set.subset_univ _)).trans
      (probReal_univ.trans_le (le_add_of_nonneg_left he))
  have h : chance D ^ 2 * V.card / 2 ≤ (accepted V t).card := le_of_not_gt ht
  unfold f
  rw [Set.indicator_of_notMem ht,add_zero]
  exact hg t (Nat.cast_le.mp (hN.trans h)) base


end
end SpectralEdge.Plant
