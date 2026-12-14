module

public import SpreadBudget

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

def level (x : Fin n → ℝ) (t : ℝ) := univ.filter (fun i => t ≤ x i)

theorem in_level {x : Fin n → ℝ} {t : ℝ} {i : Fin n} :
    i ∈ level x t ↔ t ≤ x i := by simp [level]

def Forces (x d : Fin n → ℝ) (a b κ : ℝ) (j : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)) (t : ℝ), 0 < t → j ≤ S.card → (S.card:ℝ) ≤ κ*n →
    (∀ i ∈ S, t ≤ x i) →
      a*t*((S.card:ℝ)/(2*(log ((n:ℝ)/S.card))^2)) ≤
        n*b + ∑ i ∈ univ \ S, d i * x i

theorem level_mono (x : Fin n → ℝ) {t u : ℝ} (h : u ≤ t) :
    level x t ⊆ level x u :=
  fun _ hi => in_level.mpr (h.trans (in_level.mp hi))

theorem tail_bound (x d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hK : ∑ i, exp (d i) ≤ K*n) {t : ℝ} (ht : 0 < t) (hD : 0 ≤ D) :
    (∑ i ∈ univ \ level x t, d i*x i) ≤
      t * (2*D*((level x (t*exp (-D))).card - (level x t).card : ℝ) +
        2 * exp (-D) * (K*n)) := by
  classical
  let A := level x t
  let B := level x (t * exp (-D))
  have hs : A ⊆ B := level_mono x (mul_le_of_le_one_right ht.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD)))
  have h₁ : ∑ i ∈ B \ A, d i * x i ≤ t * ∑ i ∈ B \ A, d i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left
      (not_le.mp (mt in_level.mpr ((mem_sdiff.mp hi).2))).le (hd i)
  have h₂ : ∑ i ∈ univ \ B, d i * x i ≤ t * exp (-D) * (K*n) := by
    have hb : ∑ i ∈ univ \ B, exp (d i) ≤ K*n :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (exp_pos _).le)).trans hK
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t * exp (-D)))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm (d i)]
    exact mul_le_mul (not_le.mp (mt in_level.mpr (mem_sdiff.mp hi).2)).le
      (by linarith [Real.add_one_le_exp (d i)]) (hd i) (by positivity)

  have h₃ := degree_charge (B \ A) d D hD
  have h₄ : ∑ i ∈ B \ A, exp (d i) ≤ K*n :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (exp_pos _).le)).trans hK
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)] at h₃
  have h₅ := h₃.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₄ (exp_pos (-D)).le))
  have he : univ \ A = (B \ A) ∪ (univ \ B) := by
    ext i
    have h := @hs i
    simp only [mem_sdiff,mem_union,mem_univ,true_and]
    tauto
  change (∑ i ∈ univ \ A, d i*x i) ≤ _
  rw [he, sum_union (disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi').2 (mem_sdiff.mp hi).1)]
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₅ ht.le)) h₂).trans_eq
    (by dsimp [A,B]; ring)

end SpectralEdge.Spread
end
