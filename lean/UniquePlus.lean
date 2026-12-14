module

public import UniqueExpansion

/-!
# One extra row of slack for rectangular exposures

Asking for one further witness costs one inverse tilt, at most n².
The resulting estimate is useful for r growing faster than log n.
-/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real Filter Topology
noncomputable section

variable {n k : ℕ} {d q δ κ : ℝ} {C T S : Finset (Fin n)}

def goodPlus (C : Finset (Fin n)) (r : ℕ) (κ : ℝ) (ω : Ω n) : Prop :=
  ∀ S : Finset (Fin n), r ≤ S.card → (S.card : ℝ) ≤ κ*n →
    threshold n S.card + 1 ≤ (rows C S ω).card

def deficit (C S : Finset (Fin n)) :=
  {ω | ((rows C S ω).card:ℝ) < threshold n S.card + 1}

namespace Setup
variable (g : Setup d q δ κ C T)
include g

private theorem plus_point (hk : 0 < S.card) (hs : (S.card:ℝ) ≤ κ*n)
    {ω : Ω n} (h : ω ∈ deficit C S) :
    1 ≤ (n:ℝ)^2 * (exp (2*δ*S.card) * score S C S ((S.card/n:ℝ)^2) ω) := by
  let L := log ((n:ℝ)/S.card)
  let m := ((counted S C S ω).card:ℝ)
  have hδ := g.m.hp
  have hl := g.logarithm hk hs
  have hL : 0 < L := (one_div_pos.mpr hδ).trans_le hl
  have hm : m < S.card / L^2 + 1 := lt_of_le_of_lt
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) h
  have hh : m*L ≤ δ*S.card + L := by
    apply le_of_mul_le_mul_right _ hL
    have h₁ := (div_le_iff₀ hδ).mp hl
    have h₂ := (lt_div_iff₀ (sq_pos_of_pos hL)).mp (show m-1 < S.card/L^2 by linarith only [hm])
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) S.card)
    change S.card*1 ≤ S.card*(L*δ) at h₃
    linarith only [h₂,h₃]
  have hn := g.params.n_pos
  have he : (S.card/n:ℝ)^2 = exp (-2*L) := by
    rw [show -2*L = -(L+L) by ring,exp_neg,exp_add,show exp L = _ from
      exp_log (div_pos hn (by positivity : 0 < (S.card:ℝ))),mul_inv, inv_div, sq]
  have hLn : L ≤ log (n:ℝ) := Real.log_le_log (by positivity)
    (div_le_self hn.le (by exact_mod_cast hk))
  rw [score_eq (Subset.refl _),he,← exp_nat_mul,← exp_add,
    show (n:ℝ)^2 = exp (log (n:ℝ)+log n) by rw [exp_add,exp_log hn,sq],
    ← exp_add,Real.one_le_exp_iff]
  unfold m at hh
  linarith only [hh,hLn]

private theorem plus_cost (hk : 0 < S.card) (hs : (S.card:ℝ) ≤ κ*n) :
    (fixed d q T).real (deficit C S) ≤
      (n:ℝ)^2 * (ticket (S.card/n) q T S * exp (-((1+2*δ)*S.card))) := by
  let z := (S.card:ℝ)/n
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
  have h (ω : Ω n) : (deficit C S).indicator (1 : Ω n → ℝ) ω ≤
      (n:ℝ)^2 * (exp (2*δ*S.card) * score S C S (z^2) ω) := by
    by_cases hω : ω ∈ deficit C S
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      exact g.plus_point hk hs hω
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (exp_pos _).le (score_nn _ _ _ (sq_nonneg _) _))
  have he := integral_mono (μ := fixed d q T) Integrable.of_finite Integrable.of_finite h
  rw [integral_indicator_one (Set.to_countable _).measurableSet,
    integral_const_mul,integral_const_mul] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (tilt_mean g.params T S C S (Subset.refl _)
    g.disj (sq_nonneg _) (hu.trans (by linarith [g.m.hs])) hsmall)
      (exp_pos _).le).trans ?_
  have hnn : 0 ≤ ∏ i ∈ S, costs q T i :=
    prod_nonneg fun i _ => (cost_pos g.params T i).le
  have hx := (g.scalar (Subset.refl S) hk hs hu).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _
      (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr g.params.hq)) (Nat.cast_nonneg _))))
        (pow_nonneg hz.le _))
  have hb := mul_le_mul_of_nonneg_right hx hnn
  rw [prod_mul_distrib,prod_const,ticket,prod_mul_distrib,prod_const]
  unfold z at hb
  linarith only [hb]

private def plusBlock (C : Finset (Fin n)) (k : ℕ) :=
  ⋃ S ∈ (univ : Finset (Fin n)).powerset, if S.card = k then deficit C S else ∅

private theorem plus_block (hk : 0 < k) (hs : (k:ℝ) ≤ κ*n) :
    (fixed d q T).real (plusBlock C k) ≤ (n:ℝ)^2 * exp (-δ*k) := by
  have ha (S : Finset (Fin n)) :
      (fixed d q T).real (if S.card = k then deficit C S else ∅) ≤
        (n:ℝ)^2 * (ticket (k/n) q T S * exp (-((1+2*δ)*k))) := by
    split
    next he =>
      subst k
      exact g.plus_cost hk hs
    next =>
      have ht : 0 ≤ ticket (k/n) q T S :=
        prod_nonneg fun i _ => mul_nonneg (by positivity) (cost_pos g.params T i).le
      rw [measureReal_empty]
      positivity
  unfold plusBlock
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun A _ => ha A)).trans ?_)
  rw [← mul_sum,← sum_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (g.tickets k) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem rectangular {r : ℕ} (hr : 0 < r) :
    (fixed d q T).real {ω | ¬goodPlus C r κ ω} ≤
      (n:ℝ)^2 * exp (-δ*r) / (1-exp (-δ)) := by
  let b := (n:ℝ)^2 * exp (-δ*r)
  let F (j : ℕ) := if ((r+j:ℕ):ℝ) ≤ κ*n then plusBlock C (r+j) else ∅
  have hb (j : ℕ) : (fixed d q T).real (F j) ≤ b * (exp (-δ))^j := by
    unfold F
    split
    next hs =>
      refine (g.plus_block (by omega) hs).trans_eq ?_
      unfold b
      rw [← exp_nat_mul,mul_assoc,← exp_add]
      congr 2
      push_cast
      ring
    next =>
      rw [measureReal_empty]
      unfold b
      positivity
  have hp : exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos g.m.hp)
  have ha := summable_geometric_of_lt_one (exp_pos _).le hp
  have hh := ha.sum_le_tsum (range (n+1)) (fun _ _ => pow_nonneg (exp_pos _).le _)
  rw [tsum_geometric_of_lt_one (exp_pos _).le hp] at hh
  refine (measureReal_mono (μ := fixed d q T)
    (show _ ⊆ ⋃ j ∈ range (n+1), F j from ?_) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun j _ => hb j)).trans ?_))
  · intro ω hw
    change ¬goodPlus C r κ ω at hw
    unfold goodPlus at hw
    push_neg at hw
    obtain ⟨S,h₁,h₂,h₃⟩ := hw
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h₁
    have hc := (card_le_univ S).trans (Fintype.card_fin n).le
    apply Set.mem_iUnion₂.mpr
    refine ⟨j,mem_range.mpr (by omega),?_⟩
    unfold F
    rw [← hj,if_pos h₂]
    exact Set.mem_iUnion₂.mpr ⟨S,mem_powerset.mpr (subset_univ _),by rw [if_pos rfl]; exact h₃⟩
  · rw [← mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg _) (exp_pos _).le)

end Setup
end
end SpectralEdge.Unique
