module

public import UniqueRows

/-! # A product estimate with a separate tilt for each row test -/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n : ℕ} {d q δ u : ℝ}

def costs (q : ℝ) (T : Finset (Fin n)) (i : Fin n) := if i ∈ T then q else 1
def level (d q : ℝ) (T S : Finset (Fin n)) := load (fun j => if j ∈ T then q else d) S

def factor (S : Finset (Fin n)) (u : ℝ) (k : ℕ) (σ : Row n) :=
  if hits S σ = k then u else 1

def test (A C S : Finset (Fin n)) (u : ℝ) (i : Fin n) (σ : Row n) :=
  if i ∈ A then factor S u 0 σ else if i ∈ C \ S then factor S u 1 σ else 1

def score (A C S : Finset (Fin n)) (u : ℝ) (ω : Ω n) :=
  ∏ i, test A C S u i (fun j => ω (i,j))

theorem score_nn (A C S : Finset (Fin n)) (hu : 0 ≤ u) (ω : Ω n) :
    0 ≤ score A C S u ω :=
  prod_nonneg fun _ _ => by unfold test factor; split_ifs <;> first | exact hu | exact zero_le_one

private theorem avg_factor (S : Finset (Fin n)) (u : ℝ) (k : ℕ) (a : Fin n → ℝ) :
    avg a (factor S u k) =
      1 - (1-u)*avg a (fun σ => if hits S σ = k then 1 else 0) := by
  rw [avg,avg]
  nth_rw 1 [← avg_const a]
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  unfold factor
  split_ifs <;> ring

theorem load_lower (h : Params d q n) (T S : Finset (Fin n)) :
    d * S.card / n ≤ level d q T S := by
  have he : d * S.card / n = ∑ _j ∈ S, d/n := by
    rw [sum_const,nsmul_eq_mul,mul_div_assoc,mul_comm d]
    ring
  rw [he]
  apply sum_le_sum
  intro j _
  dsimp only
  split
  · rw [h.large]
    exact div_le_div_of_nonneg_right h.hq h.n_pos.le
  · exact h.small.ge

theorem cost_pos (h : Params d q n) (T : Finset (Fin n)) (i : Fin n) :
    0 < costs q T i := by rw [costs]; split <;> first | exact h.q_pos | exact one_pos

theorem cost_one (h : Params d q n) (T : Finset (Fin n)) (i : Fin n) :
    1 ≤ costs q T i := by rw [costs]; split <;> first | exact h.hd.le.trans h.hq | exact le_rfl

theorem load_row (h : Params d q n) (T S : Finset (Fin n)) (i : Fin n) :
    load (fun j => rate d q T (i,j)) S ≤ level d q T S * costs q T i := by
  unfold level load
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  by_cases hi : i ∈ T
  · simp only [rate,hi,true_or,if_true,costs,h.large]
    nth_rw 1 [← one_mul q]
    rw [mul_div_right_comm]
    by_cases hj : j ∈ T
    · rw [if_pos hj,h.large]
      have hp := h.q_pos
      have hn := h.n_pos
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.hd.le.trans h.hq) hn.le) hp.le
    · rw [if_neg hj,h.small]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h.hd.le h.n_pos.le) h.q_pos.le
  · simp [rate,costs,hi]

theorem tilt_mean (h : Params d q n) (T A C S : Finset (Fin n))
    (hA : A ⊆ S) (hC : Disjoint C T) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hsmall : u ≤ δ * level d q T S) :
    (∫ ω, score A C S u ω ∂fixed d q T) ≤
      (∏ i ∈ A, ((1+δ)*level d q T S * costs q T i)) *
      exp (-((1-u)*(1-level d q T S)*level d q T S)*(C \ S).card) := by
  let l := level d q T S
  let m := (1-u)*(1-l)*l
  let a (i j) := rate d q T (i,j)
  have hp (i : Fin n) : 0 ≤ avg (a i) (test A C S u i) := by
    refine sum_nonneg fun σ _ => mul_nonneg (mass_nonneg _ _) ?_
    unfold test factor
    split_ifs <;> first | exact hu | exact zero_le_one
  have hb (i : Fin n) : avg (a i) (test A C S u i) ≤
      (if i ∈ A then (1+δ)*l*costs q T i else 1) *
        (if i ∈ C \ S then exp (-m) else 1) := by
    by_cases hi : i ∈ A
    · have hn : i ∉ C \ S := fun he => (mem_sdiff.mp he).2 (hA hi)
      rw [show test A C S u i = factor S u 0 by funext σ; simp [test,hi],
        if_pos hi,if_neg hn,mul_one]
      rw [avg_factor]
      have hz : 0 ≤ load (a i) S := sum_nonneg fun _ _ => prob_nonneg _ _
      have he := mul_le_mul_of_nonneg_left (zero_hit (a i) S)
        (sub_nonneg.mpr hu')
      have ht : u ≤ δ*l*costs q T i :=
        hsmall.trans (le_mul_of_one_le_right (hu.trans hsmall) (cost_one h T i))
      have hr : load (a i) S ≤ l * costs q T i := load_row h T S i
      linarith only [he,hr,ht,mul_nonneg hu hz]
    by_cases hi' : i ∈ C \ S
    · have ht := Finset.disjoint_left.mp hC (mem_sdiff.mp hi').1
      have he : a i = (fun j => if j ∈ T then q else d) := by
        funext j
        simp [a,rate,ht]
      rw [show test A C S u i = factor S u 1 by funext σ; simp [test,hi,hi'],
        if_neg hi,if_pos hi',one_mul]
      rw [avg_factor]
      have hq := mul_le_mul_of_nonneg_left (one_hit (a i) S) (sub_nonneg.mpr hu')
      have hl : load (a i) S = l := by rw [he]; rfl
      rw [hl] at hq
      exact (show _ ≤ -m + 1 by unfold m; linarith only [hq]).trans (Real.add_one_le_exp _)
    · simp only [test,hi,hi',if_true,if_false,mul_one,avg,avg_const]
      exact le_rfl
  unfold score
  rw [row_product]
  refine (prod_le_prod₀ (fun i _ => hp i) (fun i _ => hb i)).trans_eq ?_
  rw [prod_mul_distrib,← prod_filter,← prod_filter,
    show univ.filter (fun i => i ∈ A) = A by ext; simp,
    show univ.filter (fun i => i ∈ C \ S) = C \ S by ext; simp,
    prod_const, ← Real.exp_nat_mul, mul_comm ((C \ S).card : ℝ)]

end
end SpectralEdge.Unique
