module

public import RowVariance
public import UniqueScalar
public import HeavyDraw

/-! # A summable budget of exponential row and column degrees -/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real Filter Topology
noncomputable section

variable {n : ℕ} {d q : ℝ} {T : Finset (Fin n)}

theorem depth_sqrt : ∀ᶠ n : ℕ in atTop, (depth n:ℝ) ≤ Real.sqrt n := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hl
  filter_upwards [eventually_gt_atTop (0:ℕ),hs.eventually_lt_const zero_lt_one] with n hn h
  have hp : 0 < (n:ℝ) := by positivity
  change log (n:ℝ)^4 * exp (-log (n:ℝ)) < 1 at h
  rw [Real.exp_neg,Real.exp_log hp,← div_eq_mul_inv,div_lt_iff₀ hp,one_mul] at h
  refine (Nat.floor_le (sq_nonneg (log (n:ℝ)))).trans (Real.le_sqrt_of_sq_le ?_)
  rw [← pow_mul]
  exact h.le

theorem magnitude (hd : 1 < d) : ∀ᶠ n : ℕ in atTop,
    Params d (intensity n) n ∧ intensity n ≤ Real.sqrt n ∧
      exp (2+(exp 2-1)*intensity n) ≤ Real.sqrt n := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq : Tendsto intensity atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hl.eventually (eventually_ge_atTop (b^2))] with n h
    exact Real.le_sqrt_of_sq_le h
  filter_upwards [eventually_gt_atTop (0:ℕ), hq.eventually (eventually_ge_atTop d),
    hq.eventually (eventually_ge_atTop (2*exp 2+4))] with n hn h₁ h₂
  have hp : 0 < (n:ℝ) := by positivity
  change d ≤ intensity n at h₁
  change 2*exp 2+4 ≤ intensity n at h₂
  have hq₂ : intensity n ^2 = log (n:ℝ) := Real.sq_sqrt
    (Real.log_nonneg (by exact_mod_cast hn))
  have hq₁ := Real.log_le_sub_one_of_pos hp
  refine ⟨⟨hd,h₁,by nlinarith⟩,Real.le_sqrt_of_sq_le (by linarith),?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← exp_add, ← Real.le_log_iff_exp_le hp]
  nlinarith only [h₁,hq₂,hd,mul_le_mul_of_nonneg_right h₂ (zero_lt_one.trans (hd.trans_le h₁)).le]

theorem universal_load (h : Params d q n) (T : Finset (Fin n)) (i : Fin n) :
    load (fun j => rate d q T (i,j)) univ ≤ q := by
  have he : (∑ _j : Fin n, q/n) = q := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ h.n_pos.ne']
  refine le_trans ?_ he.le
  apply sum_le_sum
  intro j _
  simp only [rate]
  split
  · exact h.large.le
  · rw [h.small]
    exact div_le_div_of_nonneg_right h.hq h.n_pos.le

theorem light_load (h : Params d q n) (ht : q*T.card ≤ n) {i : Fin n} (hi : i ∉ T) :
    load (fun j => rate d q T (i,j)) univ ≤ d+1 := by
  have he : (fun j => rate d q T (i,j)) = (fun j => if j ∈ T then q else d) := by
    funext j; simp [rate,hi]
  rw [he]
  change level d q T univ ≤ _
  apply le_of_mul_le_mul_right _ h.n_pos
  rw [load_exact h,card_univ,Fintype.card_fin,univ_inter]
  linarith only [ht,mul_nonneg (zero_lt_one.trans h.hd).le (Nat.cast_nonneg (α := ℝ) T.card)]

def cap (d : ℝ) := exp (1+(exp 1-1)*(d+1))

theorem row_m2 (h : Params d q n) (hm : exp (2+(exp 2-1)*q) ≤ Real.sqrt n)
    (T : Finset (Fin n)) (i : Fin n) :
    (∫ ω, rowValue i ω ^2 ∂fixed d q T) ≤ Real.sqrt n := by
  refine (row_mgf d q T i 2).trans ?_
  rw [Nat.cast_ofNat]
  exact le_trans (Real.exp_le_exp.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (universal_load h T i)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num)))))) hm

theorem row_m1 (h : Params d q n) (hm : exp (2+(exp 2-1)*q) ≤ Real.sqrt n)
    (ht : q*T.card ≤ n) (i : Fin n) :
    (∫ ω, rowValue i ω ∂fixed d q T) ≤ cap d + (if i ∈ T then Real.sqrt n else 0) := by
  have he := row_mgf d q T i 1
  simp only [pow_one,Nat.cast_one] at he
  refine he.trans ?_
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    refine le_add_of_nonneg_of_le (exp_pos _).le (le_trans ?_ hm)
    have hl := universal_load h T i
    have h₁ := mul_le_mul_of_nonneg_left hl
      (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one))
    have h₂ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 2)) h.q_pos.le
    exact exp_le_exp.mpr (by linarith only [h₁,h₂])
  · rw [if_neg hi,add_zero]
    exact exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left (light_load h ht hi)
      (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one))))

theorem charge_bound (h : Params d q n) (hm : exp (2+(exp 2-1)*q) ≤ Real.sqrt n)
    (ht : q*T.card ≤ n) (ht' : (T.card:ℝ) ≤ Real.sqrt n) :
    (fixed d q T).real {ω | (cap d + 2)*n < charge (trans ω)} ≤ 1/Real.sqrt n := by
  let P := fixed d q T
  let f := fun _ : Fin n => scoreRow (n := n)
  have hmean : (∫ ω, rowSum f ω ∂P) ≤ (cap d+1)*n := by
    unfold rowSum
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    refine (sum_le_sum (fun i _ => row_m1 h hm ht i)).trans ?_
    rw [sum_add_distrib,← sum_filter,show univ.filter (fun i => i ∈ T) = T by ext; simp,
      sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right ht' (Real.sqrt_nonneg (n:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have ha := row_cheb d q T f (row_m2 h hm T) h.n_pos
  have he : (n:ℝ)*Real.sqrt n / (n:ℝ)^2 = 1/Real.sqrt n := by
    rw [div_eq_div_iff (sq_pos_of_pos h.n_pos).ne' (Real.sqrt_pos.mpr h.n_pos).ne',
      mul_assoc,← sq,Real.sq_sqrt h.n_pos.le,one_mul,sq]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (ha.trans_eq he)
  intro ω hω
  change (cap d + 2)*n < rowSum f ω at hω
  change (n:ℝ) ≤ |rowSum f ω - (∫ σ, rowSum f σ ∂P)|
  exact le_trans (by linarith only [hω,hmean]) (le_abs_self _)

theorem degree (hd : 1 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n), T.card ≤ depth n →
      (fixed d (intensity n) T).real
        {ω | K*n < charge ω ∨ K*n < charge (trans ω)} ≤ 2/Real.sqrt n := by
  refine ⟨cap d + 2,by unfold cap; linarith [exp_pos (1+(exp 1-1)*(d+1))],?_⟩
  filter_upwards [magnitude hd,depth_sqrt] with n ⟨h,h₁,h₂⟩ hs
  intro T ht
  have ht' := (Nat.cast_le.mpr ht).trans hs
  have hc := charge_bound h h₂ ((mul_le_mul h₁ ht' (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    ((sq _).symm.trans (Real.sq_sqrt (Nat.cast_nonneg n)))) ht'
  let E := {ω : Ω n | (cap d+2)*n < charge ω}
  change (fixed d (intensity n) T).real (E ∪ trans ⁻¹' E) ≤ _
  have he : (fixed d (intensity n) T).real E ≤ 1/Real.sqrt n :=
    (trans_event d (intensity n) T E).symm.trans_le hc
  exact (measureReal_union_le _ _).trans ((add_le_add he hc).trans_eq (by ring))

end
end SpectralEdge.Unique
