module

public import Spread
public import UniqueRows

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S C : Finset (Fin n)}
  {ω : Ω n} {t : ℝ} {z : ℂ}

/-- Matrix row applied to a family of Hilbert space vectors.
Zero padding permits rectangular submatrices as well. -/
def action (ω : Ω n) (z : ℂ) (v : Fin n → E) (i : Fin n) :=
  (∑ j, if ω (i,j) then v j else 0) - z • v i

def degree (ω : Ω n) (j : Fin n) :=
  1 + ∑ i, if ω (i,j) then (1:ℝ) else 0

theorem degree_pos (ω : Ω n) (j : Fin n) : 1 ≤ degree ω j := by
  unfold degree
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> norm_num)

def restricted (ω : Ω n) (z : ℂ) (S : Finset (Fin n)) (v : Fin n → E) (i : Fin n) :=
  (∑ j ∈ S, if ω (i,j) then v j else 0) - (if i ∈ S then z • v i else 0)

theorem witness_row {i : Fin n} (hi : i ∈ rows C S ω) (ha : a ≤ 1) (haz : a ≤ ‖z‖)
    (ht : 0 < t) (v : Fin n → E) (hv : ∀ j ∈ S, t ≤ ‖v j‖) :
    a*t ≤ ‖restricted ω z S v i‖ := by
  have h := (mem_filter.mp hi).2
  unfold hits at h
  rw [restricted,← sum_filter]
  by_cases his : i ∈ S
  · rw [if_pos his] at h ⊢
    rw [card_eq_zero.mp h,sum_empty,zero_sub,norm_neg,norm_smul]
    exact mul_le_mul haz (hv _ his) ht.le (norm_nonneg _)
  rw [if_neg his] at h ⊢
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  have hjs : j ∈ S := (mem_filter.mp (hj.symm ▸ (mem_singleton_self j))).1
  rw [hj,sum_singleton,sub_zero]
  exact (mul_le_of_le_one_left ht.le ha).trans (hv j hjs)

theorem split_row (ω : Ω n) (z : ℂ) (S : Finset (Fin n)) (v : Fin n → E) (i : Fin n) :
    restricted ω z S v i + restricted ω z (univ \ S) v i = action ω z v i := by
  rw [restricted, restricted, sub_add_sub_comm, add_comm (∑ j ∈ S, _),
    sum_sdiff (subset_univ S), action]
  by_cases hi : i ∈ S <;> simp [hi]

theorem tail_sum (ω : Ω n) (z : ℂ) (S : Finset (Fin n)) (v : Fin n → E) :
    ∑ i, ‖restricted ω z S v i‖ ≤
      ∑ j ∈ S, ((1+‖z‖)*degree ω j) * ‖v j‖ := by
  calc
    _ ≤ ∑ i, ((∑ j ∈ S, (if ω (i,j) then (1:ℝ) else 0) * ‖v j‖) +
          if i ∈ S then ‖z‖*‖v i‖ else 0) := by
      apply sum_le_sum
      intro i _
      apply (norm_sub_le _ _).trans
      refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum (fun j _ => ?_))) ?_
      · by_cases hj : ω (i,j) = true <;> simp [hj]
      · by_cases hi : i ∈ S <;> simp [hi,norm_smul]
    _ = ∑ j ∈ S, ((∑ i, if ω (i,j) then (1:ℝ) else 0) * ‖v j‖ + ‖z‖*‖v j‖) := by
      rw [sum_add_distrib,sum_comm, ← sum_filter]
      simp only [show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_add_distrib,sum_mul]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      have h : 0 ≤ ∑ i, if ω (i,j) then (1:ℝ) else 0 :=
        sum_nonneg fun _ _ => by split <;> norm_num
      unfold degree
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [mul_nonneg (norm_nonneg z) h]

end SpectralEdge.Spread
end
