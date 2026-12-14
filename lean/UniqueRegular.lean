module

public import UniqueExpansion
public import UniquePlus
public import UniqueDegree
public import BottomScale

/-! # One event for both directions and all exposures -/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Bottom Finset MeasureTheory Real Filter Topology
noncomputable section

variable {d δ κ : ℝ} {n : ℕ}

def Regular (I T : Finset (Fin n)) (κ K : ℝ) (ω : Ω n) : Prop :=
  charge ω ≤ K*n ∧ charge (trans ω) ≤ K*n ∧
  anchored I T κ ω ∧ anchored I T κ (trans ω) ∧
  goodPlus I (pause n / 200) κ ω ∧ goodPlus I (pause n / 200) κ (trans ω)

private theorem late_error (d : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (finish n:ℝ) * (exp (-δ-δ*(intensity n-d))/(1-exp (-δ))))
      atTop (𝓝 0) := by
  have h₀ : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq : Tendsto intensity atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hl.eventually (eventually_ge_atTop (b^2))] with n h
    exact Real.le_sqrt_of_sq_le h
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (hq.const_mul_atTop hδ)
  have ht := (h.mul_const (exp (-δ+δ*d)/(δ^4*(1-exp (-δ)))))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he : intensity n ^ 2 = log (n:ℝ) := Real.sq_sqrt
    (Real.log_nonneg (by exact_mod_cast hn))
  have hf : (finish n:ℝ) ≤ (intensity n)^4 := by
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,he]
    exact Nat.floor_le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤
    exp (-δ-δ*(intensity n-d))/(1-exp (-δ)))).trans_eq ?_
  simp only [Function.comp_apply]
  rw [show -δ-δ*(intensity n-d) = -(δ*intensity n)+(-δ+δ*d) by ring,exp_add]
  field_simp

private theorem early_error (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * exp (-δ*((pause n / 200 : ℕ):ℝ)) / (1-exp (-δ)))
      atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp hl
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  suffices hz : Tendsto (fun n : ℕ => (n:ℝ)^2 * exp (-δ*((pause n / 200 : ℕ):ℝ)))
      atTop (𝓝 0) by simpa using hz.div_const (1-exp (-δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),hp.eventually (eventually_ge_atTop (1200/δ)),
    pause_infty.eventually (eventually_ge_atTop 400)] with n hn h₁ h₂
  have hln : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
  have hnp : 0 < (n:ℝ) := by positivity
  change 1200/δ ≤ log (n:ℝ) ^ (3/4:ℝ) at h₁
  have h₃ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp h₁) hln.le
  rw [← mul_assoc] at h₃
  have h₄ : log (n:ℝ) * log (n:ℝ) ^ (3/4:ℝ) ≤ (pause n:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [show (7/4:ℝ) = 1+3/4 by norm_num, Real.rpow_add hln,Real.rpow_one]
  have h₅ : (pause n:ℝ) ≤ 400 * ((pause n / 200 : ℕ):ℝ) := by
    exact_mod_cast (show pause n ≤ 400*(pause n / 200) by omega)
  have he : -δ*((pause n / 200 : ℕ):ℝ) ≤ -(3*log (n:ℝ)) := by
    linarith only [h₃,mul_le_mul_of_nonneg_right (h₄.trans h₅) hδ.le]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (sq_nonneg _)).trans_eq ?_
  rw [Real.exp_neg,show 3*log (n:ℝ) = (↑(3:ℕ):ℝ)*log n by norm_num,Real.exp_nat_mul,
    Real.exp_log hnp]
  change (n:ℝ)^2 * ((n:ℝ)^3)⁻¹ = (n:ℝ)⁻¹
  field_simp

theorem regular (hd : 1 < d) :
    ∃ δ κ K : ℝ, 0 < δ ∧ 0 < κ ∧ κ * Real.exp 1 ≤ 1 ∧ 1 ≤ K ∧
      ∃ err : ℕ → ℝ, (∀ n, 0 ≤ err n) ∧ Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ I T : Finset (Fin n), Disjoint I T →
          (1-δ)*n ≤ (I.card:ℝ) → T.card = finish n →
          (fixed d (intensity n) T).real {ω | ¬Regular I T κ K ω} ≤ err n := by
  obtain ⟨δ,κ,m⟩ := margins_exist hd
  obtain ⟨K,hK,hdeg⟩ := degree hd
  let a (n : ℕ) := (finish n:ℝ) * (exp (-δ-δ*(intensity n-d))/(1-exp (-δ)))
  let b (n : ℕ) := (n:ℝ)^2 * exp (-δ*((pause n / 200 : ℕ):ℝ)) / (1-exp (-δ))
  have h₀ : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos m.hp))
  have hκ : κ * exp 1 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right m.he (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith only [(le_div_iff₀ m.hp).mpr (show 1*δ ≤ 1 by linarith [m.hs])]
  refine ⟨δ,κ,K,m.hp,m.hk,hκ,hK,fun n => 2/Real.sqrt n + ((a n+b n)+(a n+b n)),
    fun n => by unfold a b; positivity,?_,?_⟩
  · have h := (late_error d m.hp).add (early_error m.hp)
    have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
      apply tendsto_atTop.mpr
      intro r
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (r^2))] with n hn
      exact Real.le_sqrt_of_sq_le hn
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop hs (a := (2:ℝ))).add (h.add h)
  filter_upwards [hdeg,eventually_setup m,pause_infty.eventually (eventually_ge_atTop 200)]
    with n h₁ h₂ h₃
  intro I T hIT hI hT
  have ht : T.card ≤ depth n := hT.le
  have g := h₂ I T hIT hI ht
  let P := fixed d (intensity n) T
  let E := {ω : Ω n | ¬anchored I T κ ω} ∪ {ω | ¬goodPlus I (pause n/200) κ ω}
  have hE : P.real E ≤ a n + b n := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ (g.rectangular (by omega)))
    simpa only [a,hT] using g.extra
  have hE' : P.real (trans ⁻¹' E) ≤ a n + b n :=
    (trans_event d (intensity n) T E).trans_le hE
  let R := {ω : Ω n | K*n < charge ω ∨ K*n < charge (trans ω)}
  have hR : P.real R ≤ 2/Real.sqrt n := h₁ T ht
  refine (measureReal_mono (μ := P) (show _ ⊆ R ∪ (E ∪ trans ⁻¹' E) from ?_)).trans
    ((measureReal_union_le _ _).trans (add_le_add hR
      ((measureReal_union_le _ _).trans (add_le_add hE hE'))))
  intro ω hw
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_setOf_eq,R,E]
  change ¬Regular I T κ K ω at hw
  by_contra! h
  exact hw ⟨h.1.1,h.1.2,h.2.1.1,h.2.2.1,h.2.1.2,h.2.2.2⟩


end
end SpectralEdge.Unique
