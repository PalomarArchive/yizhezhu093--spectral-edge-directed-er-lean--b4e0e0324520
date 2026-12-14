module

public import UniqueCost

/-!
# Summing over the possible column sets

We sum the products of vertex weights by expanding a single generating
polynomial. This avoids a separate union bound for each possible count
of planted vertices inside S.
-/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n k : ℕ} {d q δ κ : ℝ} {C T : Finset (Fin n)}

/-- D contains the distinguished columns. The other columns are
enumerated by A. The event never tests rows of D outside A. -/
def block (C D : Finset (Fin n)) (k : ℕ) :=
  ⋃ A ∈ (univ : Finset (Fin n)).powerset,
    if (A ∪ D).card = k then few A C (A ∪ D) else ∅

namespace Setup
variable (g : Setup d q δ κ C T)
include g

theorem weight_sum : (∑ i, costs q T i) ≤ (1+δ)*n := by
  have h (i : Fin n) : costs q T i ≤ 1+(if i ∈ T then q else 0) := by
    unfold costs; split <;> linarith
  have hi := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun i => i ∈ T) = T by ext; simp,
    sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hi
  linarith only [hi,g.heavy,mul_nonneg g.m.hp.le g.params.n_pos.le]

theorem tickets (k : ℕ) :
    (∑ A ∈ (univ : Finset (Fin n)).powerset, ticket (k/n) q T A) ≤ exp ((1+δ)*k) := by
  let z := (k:ℝ)/n
  have hz : 0 ≤ z := by unfold z; positivity
  unfold ticket
  rw [← prod_one_add]
  have he (i : Fin n) : 1 + z*costs q T i ≤ exp (z*costs q T i) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
    (mul_nonneg hz (cost_pos g.params T i).le)) (fun i _ => he i)).trans ?_
  rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left g.weight_sum hz).trans_eq ?_
  unfold z
  have hn := g.params.n_pos.ne'
  field_simp

theorem block_bound (D : Finset (Fin n)) (hk : 0 < k) (hs : (k:ℝ) ≤ κ*n) :
    (fixed d q T).real (block C D k) ≤ exp (-δ*k-δ*(q-d)*(D ∩ T).card) := by
  let b := exp (-((1+2*δ)*k)-δ*(q-d)*(D ∩ T).card)
  have hb : 0 ≤ b := (exp_pos _).le
  have ha (A : Finset (Fin n)) :
      (fixed d q T).real (if (A ∪ D).card = k then few A C (A ∪ D) else ∅) ≤
        ticket (k/n) q T A * b := by
    have ht : 0 ≤ ticket (k/n) q T A :=
      prod_nonneg fun i _ => mul_nonneg (by positivity) (cost_pos g.params T i).le
    split
    next he =>
      have hx := g.cost (A := A) (S := A ∪ D) subset_union_left (by rwa [he]) (by rwa [he])
      rw [he] at hx
      refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg g.m.hp.le (sub_nonneg.mpr g.params.hq))) _)) ht)
      exact_mod_cast card_le_card (show D ∩ T ⊆ (A ∪ D) ∩ T from
        inter_subset_inter subset_union_right (Subset.refl _))
    next =>
      rw [measureReal_empty]
      exact mul_nonneg ht hb
  unfold block
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun A _ => ha A)).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (g.tickets k) hb).trans_eq ?_
  rw [show b = exp _ from rfl,← Real.exp_add]
  congr 1
  ring

theorem all_blocks (D : Finset (Fin n)) {r : ℕ} (hr : 0 < r) :
    (fixed d q T).real {ω | ∃ k : ℕ, r ≤ k ∧ (k:ℝ) ≤ κ*n ∧ k ≤ n ∧ ω ∈ block C D k} ≤
      exp (-δ*r-δ*(q-d)*(D ∩ T).card) / (1-exp (-δ)) := by
  let b := exp (-δ*r-δ*(q-d)*(D ∩ T).card)
  let F (j : ℕ) := if ((r+j:ℕ):ℝ) ≤ κ*n then block C D (r+j) else ∅
  have hb (j : ℕ) : (fixed d q T).real (F j) ≤ b * (exp (-δ))^j := by
    unfold F
    split
    next hs =>
      refine (g.block_bound D (by omega) hs).trans_eq ?_
      unfold b
      rw [← exp_nat_mul,← exp_add]
      congr 1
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
  · rintro ω ⟨k,hk,hs,hkn,hω⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    apply Set.mem_iUnion₂.mpr
    exact ⟨j,mem_range.mpr (by omega),by unfold F; rwa [if_pos hs]⟩
  · rw [← mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

end Setup
end
end SpectralEdge.Unique
