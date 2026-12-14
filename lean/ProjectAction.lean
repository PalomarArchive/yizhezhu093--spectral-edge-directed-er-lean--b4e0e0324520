module

public import ProjectedRows

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

variable {M : Mat p q}

theorem act_matrix (ω : Ω n) (z : ℂ) (v : Fin n → H q) (i : Fin n) :
    action ω z v i = ∑ j, (shifted z ω i j) • v j := by
  have he (j : Fin n) :
      (shifted z ω i j) • v j =
        (if ω (i,j) then v j else 0) - (if j = i then z • v i else 0) := by
    by_cases hj : j = i
    · subst j
      simp [shifted,Bernoulli.matrix,ite_smul,sub_smul]
    simp [shifted,Bernoulli.matrix,Matrix.one_apply,ite_smul,hj,Ne.symm hj]
  simp_rw [he]
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _)]
  rfl

theorem act_embed (P : Mat q q) (hM : M = block ω z e f) (i : Fin p) :
    ‖action ω z (embed f P) (e i)‖^2 = energy ((M * P) i) := by
  rw [act_matrix, ← sum_subset (subset_univ (inds f)) (by
    intro j _ hj
    rw [off_support _ j hj, smul_zero]), inds,sum_map]
  simp_rw [embed_at]
  have he : (∑ j, shifted z ω (e i) (f j) • (EuclideanSpace.equiv (Fin q) ℂ).symm (P j))
      = (EuclideanSpace.equiv (Fin q) ℂ).symm ((M * P) i) := by
    rw [show (M * P) i = ∑ j, M i j • P j from by
      ext l; simp [Matrix.mul_apply,Finset.sum_apply]]
    simp only [map_sum,map_smul,hM,block,Matrix.submatrix_apply]
  rw [he,norm_row]
  rfl

theorem total_sq (M : Mat p q) (f : Fin q ↪ Fin n) (hl : ℓ ≤ q) :
    (∑ i, ‖embed f (projection M ℓ) i‖^2) = ((q-ℓ:ℕ):ℝ) := by
  rw [← sum_subset (subset_univ (inds f)) (by
    intro j _ hj
    rw [off_support _ j hj, norm_zero]; norm_num), inds, sum_map]
  simp_rw [embedded_sq]
  exact projection_total M hl

end SpectralEdge.Spread
end
