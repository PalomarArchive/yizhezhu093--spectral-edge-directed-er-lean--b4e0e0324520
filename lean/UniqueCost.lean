module

public import UniqueScalar

/-!
# Cost of a prescribed set of columns

A denotes the tested rows inside S. Taking A=S handles the square
matrix. Taking A=S.erase h does not use the row of the extra column h.
-/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n : ℕ} {d q δ κ : ℝ} {C T S A : Finset (Fin n)}

def counted (A C S : Finset (Fin n)) (ω : Ω n) :=
  rows C S ω ∩ (A ∪ (C \ S))

def few (A C S : Finset (Fin n)) : Set (Ω n) :=
  {ω | ((counted A C S ω).card:ℝ) ≤ threshold n S.card}

def ticket (z q : ℝ) (T A : Finset (Fin n)) := ∏ i ∈ A, z*costs q T i

theorem score_eq (ha : A ⊆ S) (C : Finset (Fin n)) (u : ℝ) (ω : Ω n) :
    score A C S u ω = u^(counted A C S ω).card := by
  have ht (i : Fin n) : test A C S u i (fun j => ω (i,j)) =
      if i ∈ counted A C S ω then u else 1 := by
    by_cases hi : i ∈ A
    · simp [test,factor,counted,rows,hi,ha hi]
    by_cases hs : i ∈ S
    · simp [test,counted,hi,hs]
    by_cases hc : i ∈ C <;> simp [test,factor,counted,rows,hi,hs,hc]
  unfold score
  simp_rw [ht]
  rw [← prod_filter, show univ.filter (fun i => i ∈ counted A C S ω) = counted A C S ω
    by ext; simp,prod_const]

theorem score_large (ha : A ⊆ S) (hk : 0 < S.card) (hn : 0 < (n:ℝ))
    (hp : 0 < δ) (hl : 1/δ ≤ log ((n:ℝ)/S.card)) {ω : Ω n}
    (h : ω ∈ few A C S) :
    1 ≤ exp (2*δ*S.card) * score A C S ((S.card/n:ℝ)^2) ω := by
  let L := log ((n:ℝ)/S.card)
  let m := ((counted A C S ω).card:ℝ)
  have hL : 0 < L := (one_div_pos.mpr hp).trans_le hl
  have hm : m ≤ S.card / L^2 := h
  have hh : m*L ≤ δ*S.card := by
    have h₁ := (div_le_iff₀ hp).mp hl
    have h₂ := (le_div_iff₀ (sq_pos_of_pos hL)).mp hm
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m*L by unfold m; positivity)
    have h₄ := mul_le_mul_of_nonneg_right h₂ hp.le
    change m*L*1 ≤ m*L*(L*δ) at h₃
    linarith only [h₃,h₄]
  have he : (S.card/n:ℝ)^2 = exp (-2*L) := by
    rw [show -2*L = -(L+L) by ring,exp_neg,exp_add,show exp L = _ from
      exp_log (div_pos hn (by positivity : 0 < (S.card:ℝ))),mul_inv, inv_div, sq]
  rw [score_eq ha, he,← exp_nat_mul,← exp_add,Real.one_le_exp_iff]
  unfold m at hh
  linarith only [hh]

namespace Setup
variable (g : Setup d q δ κ C T)
include g

theorem cost (ha : A ⊆ S) (hk : 0 < S.card) (hs : (S.card:ℝ) ≤ κ*n) :
    (fixed d q T).real (few A C S) ≤
      ticket (S.card/n) q T A * exp (-((1+2*δ)*S.card)-δ*(q-d)*(S ∩ T).card) := by
  let z := (S.card:ℝ)/n
  let P := fixed d q T
  have hd := g.m.hp
  have hn := g.params.n_pos
  have hz : 0 < z := div_pos (by positivity) hn
  have hz₁ : z ≤ δ := ((div_le_iff₀ hn).mpr hs).trans g.m.hκ
  have hl : z ≤ level d q T S := by
    refine (le_mul_of_one_le_left hz.le g.m.hd.le).trans ?_
    rw [show z = (S.card:ℝ)/n from rfl,← mul_div_assoc]
    exact load_lower g.params T S
  have hu : z^2 ≤ δ := by nlinarith [g.m.hs]
  have hsmall : z^2 ≤ δ*level d q T S := by
    rw [sq]
    exact mul_le_mul hz₁ hl hz.le hd.le
  let F := (few A C S).indicator (1 : Ω n → ℝ)
  have h (ω : Ω n) : F ω ≤ exp (2*δ*S.card) * score A C S (z^2) ω := by
    unfold F
    by_cases hω : ω ∈ few A C S
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      exact score_large ha hk hn hd (g.logarithm hk hs) hω
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (exp_pos _).le (score_nn _ _ _ (sq_nonneg _) _)
  have he := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h
  unfold F P at he
  rw [integral_indicator_one (Set.to_countable _).measurableSet,integral_const_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (tilt_mean g.params T A C S ha
    g.disj (sq_nonneg _) (hu.trans (by linarith [g.m.hs])) hsmall)
      (exp_pos _).le).trans ?_)
  have hnn : 0 ≤ ∏ i ∈ A, costs q T i :=
    prod_nonneg fun i _ => (cost_pos g.params T i).le
  have hb := mul_le_mul_of_nonneg_right (g.scalar ha hk hs hu) hnn
  rw [prod_mul_distrib,prod_const,ticket,prod_mul_distrib,prod_const]
  linarith only [hb]

end Setup
end
end SpectralEdge.Unique
