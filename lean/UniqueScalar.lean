module

public import UniqueTilt

/-! # Balancing the entropy of a vertex set against its witness probability -/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n : ℕ} {d q δ κ : ℝ} {C T : Finset (Fin n)}

structure Margins (d δ κ : ℝ) : Prop where
  hd : 1 < d
  hp : 0 < δ
  hs : δ ≤ 1/8
  hm : 1 + log d + (4*d+5)*δ ≤ d
  hc : 1 ≤ (1-5*δ)*d
  hk : 0 < κ
  hκ : κ ≤ δ
  hdκ : d*κ ≤ δ/2
  he : κ ≤ exp (-(1/δ))

structure Setup (d q δ κ : ℝ) (C T : Finset (Fin n)) : Prop where
  params : Params d q n
  m : Margins d δ κ
  disj : Disjoint C T
  core : (1-δ)*n ≤ (C.card:ℝ)
  heavy : q*T.card ≤ (δ/2)*n

theorem margins_exist (hd : 1 < d) : ∃ δ κ, Margins d δ κ := by
  have h₁ := zero_lt_one.trans hd
  have h₂ := Real.log_lt_sub_one_of_pos h₁ hd.ne'
  let δ := min (1/8) ((d-1-log d)/(5*d+5))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  let κ := min δ (min (δ/2/d) (exp (-(1/δ))))
  have hl := (le_div_iff₀ (show 0 < 5*d+5 by positivity)).mp
    (show δ ≤ (d-1-log d)/(5*d+5) from min_le_right _ _)
  refine ⟨δ,κ,hd,hδ,min_le_left _ _,?_,?_,by unfold κ; positivity,min_le_left _ _,?_,
    (min_le_right _ _).trans (min_le_right _ _)⟩
  · linarith [mul_pos h₁ hδ]
  · linarith [Real.log_nonneg hd.le]
  · rw [mul_comm,← le_div_iff₀ h₁]
    exact (min_le_right _ _).trans (min_le_left _ _)

theorem load_exact (h : Params d q n) (T S : Finset (Fin n)) :
    level d q T S * n = d*S.card+(q-d)*(S ∩ T).card := by
  unfold level load
  rw [sum_mul]
  have he (j : Fin n) : prob (if j ∈ T then q else d) n * n =
      d + (if j ∈ T then q-d else 0) := by
    split <;> simp [h.large,h.small,h.n_pos.ne']
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,show S.filter (fun j => j ∈ T) = S ∩ T by ext; simp,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

namespace Setup
variable (g : Setup d q δ κ C T)
include g

theorem positive {S : Finset (Fin n)} (hs : 0 < S.card) : 0 < level d q T S :=
  (div_pos (mul_pos (zero_lt_one.trans g.m.hd) (by positivity)) g.params.n_pos).trans_le
    (load_lower g.params T S)

theorem sparse {S : Finset (Fin n)} (hs : (S.card : ℝ) ≤ κ*n) : level d q T S ≤ δ := by
  apply le_of_mul_le_mul_right _ g.params.n_pos
  rw [load_exact g.params]
  have hi : ((S ∩ T).card : ℝ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_right
  have hd := (zero_lt_one.trans g.params.hd).le
  have h₁ := (mul_le_mul_of_nonneg_left hs hd).trans_eq (mul_assoc d κ (n:ℝ)).symm
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right g.m.hdκ g.params.n_pos.le)
  have h₃ := mul_le_mul (sub_le_self q hd) hi (by positivity) g.params.q_pos.le
  linarith only [h₂,h₃,g.heavy]

theorem outer {S : Finset (Fin n)} (hs : (S.card : ℝ) ≤ κ*n)
    {u : ℝ} (hu : u ≤ δ) :
    (1-4*δ)*n ≤ (1-u)*(1-level d q T S)*((C \ S).card:ℝ) := by
  have hc : (C.card:ℝ) ≤ (C \ S).card + (S.card:ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s := C) (t := S)
  have h₁ := hs.trans (mul_le_mul_of_nonneg_right g.m.hκ g.params.n_pos.le)
  have h₂ : (1-2*δ)*n ≤ ((C \ S).card:ℝ) := by linarith only [g.core,hc,h₁]
  have h₃ : 1-2*δ ≤ (1-u)*(1-level d q T S) := by
    have hl : 0 ≤ 1-δ := by linarith [g.m.hs]
    refine le_trans ?_ (mul_le_mul (sub_le_sub_left hu 1)
      (sub_le_sub_left (g.sparse hs) 1) hl (by linarith [g.m.hs]))
    linarith only [sq_nonneg δ]
  have h₄ : 0 ≤ 1-2*δ := by linarith [g.m.hs]
  refine le_trans ?_ (mul_le_mul h₃ h₂ (mul_nonneg h₄ g.params.n_pos.le) (h₄.trans h₃))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg δ]) g.params.n_pos.le

theorem logarithm {k : ℕ} (hk : 0 < k) (hs : (k:ℝ) ≤ κ*n) :
    1/δ ≤ log ((n:ℝ)/k) := by
  rw [Real.le_log_iff_exp_le (div_pos g.params.n_pos (by positivity)),le_div_iff₀ (by positivity)]
  have h₁ := hs.trans (mul_le_mul_of_nonneg_right g.m.he g.params.n_pos.le)
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm] at h₁
  exact h₁

/-- Replacing the mean number of hits by its lower bound d*k/n
improves the exponent by a further δ(q−d) per heavy column. -/
theorem scalar {S A : Finset (Fin n)} (ha : A ⊆ S)
    (hk : 0 < S.card) (hs : (S.card:ℝ) ≤ κ*n) {u : ℝ} (hu : u ≤ δ) :
    (exp (2*δ*S.card) * ((1+δ)*level d q T S)^A.card) *
      exp (-((1-u)*(1-level d q T S)*level d q T S)*(C \ S).card) ≤
    ((S.card:ℝ)/n)^A.card *
      exp (-((1+2*δ)*S.card)-δ*(q-d)*(S ∩ T).card) := by
  let z := (S.card:ℝ)/n
  let l := level d q T S
  have hd := zero_lt_one.trans g.m.hd
  have hn := g.params.n_pos
  have hp : 0 < (S.card:ℝ) := by positivity
  have hl : 0 < l := g.positive hk
  have hz : 0 < z := div_pos hp hn
  have hld : d*z ≤ l := by rw [show z = _ from rfl,← mul_div_assoc]; exact load_lower g.params T S
  have hd' := g.m.hp
  have hrat : 1 ≤ (1+δ)*l/z := (one_le_div hz).mpr
    ((le_mul_of_one_le_left hz.le g.m.hd.le).trans
      (hld.trans (le_mul_of_one_le_left hl.le (by linarith))))
  have hu' := mul_le_mul_of_nonneg_right (g.outer hs hu) hl.le
  have hlog : log ((1+δ)*l/z) ≤ δ + log d + (l/(d*z)-1) := by
    rw [show (1+δ)*l/z = (1+δ)*d*(l/(d*z)) by field_simp,Real.log_mul (by positivity)
      (by positivity),Real.log_mul (by positivity) hd.ne']
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)
    linarith only [h₁,Real.log_le_sub_one_of_pos (div_pos hl (mul_pos hd hz))]
  have hlog' := mul_le_mul_of_nonneg_left hlog hp.le
  have heq : (S.card:ℝ)*(l/(d*z)-1) = ((q-d)*(S ∩ T).card)/d := by
    rw [show (q-d)*((S ∩ T).card:ℝ) = l*n-d*S.card by
      unfold l; linarith only [load_exact g.params T S]]
    unfold z
    field_simp
  have ha' : ((A.card:ℝ)*log ((1+δ)*l/z)) ≤ (S.card:ℝ)*log ((1+δ)*l/z) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ha) (Real.log_nonneg hrat)
  have hcoeff : 1/d ≤ 1-5*δ := by
    rw [div_le_iff₀ hd]
    exact g.m.hc
  have hcorr := mul_le_mul_of_nonneg_right hcoeff
    (mul_nonneg (sub_nonneg.mpr g.params.hq) (Nat.cast_nonneg (S ∩ T).card))
  rw [one_div, inv_mul_eq_div] at hcorr
  have hgap := mul_le_mul_of_nonneg_right g.m.hm hp.le
  have hmean : l*n = d*S.card+(q-d)*(S ∩ T).card := load_exact g.params T S
  have he₁ := congrArg (fun x : ℝ => (1-4*δ)*x) hmean
  have hab : 2*δ*S.card + (A.card:ℝ)*log ((1+δ)*l/z) +
      (-((1-u)*(1-l)*l)*(C \ S).card) ≤
      -((1+2*δ)*S.card)-δ*(q-d)*(S ∩ T).card := by
    change (1-4*δ)*n*l ≤ (1-u)*(1-l)*((C \ S).card:ℝ)*l at hu'
    linarith only [ha',hlog',heq,hcorr,hgap,he₁,hu']
  have he := Real.exp_le_exp.mpr hab
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity),div_pow] at he
  change (exp _ * ((1+δ)*l)^A.card) * exp _ ≤ z^A.card * exp _
  rw [mul_comm (z^A.card), ← div_le_iff₀ (pow_pos hz _)]
  rwa [show (exp (2*δ*S.card) * ((1+δ)*l)^A.card) *
      exp (-((1-u)*(1-l)*l)*(C \ S).card) / z^A.card =
      exp (2*δ*S.card) * (((1+δ)*l)^A.card/z^A.card) *
      exp (-((1-u)*(1-l)*l)*(C \ S).card) by ring]

end Setup
end
end SpectralEdge.Unique
