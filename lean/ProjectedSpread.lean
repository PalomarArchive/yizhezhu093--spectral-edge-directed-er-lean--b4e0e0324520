module

public import ProjectAction
public import ProjectSet
public import PlantStream
public import UniqueDegree

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

variable {M : Mat p q}

theorem embedded_row_norm (M : Mat p q) (f : Fin q ↪ Fin n) (ℓ : ℕ) (i : Fin n) :
    ‖embed f (projection M ℓ) i‖ ≤ 1 := by
  by_cases hi : i ∈ inds f
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    have he := projection_row M ℓ j
    rw [← embedded_sq f] at he
    nlinarith
  rw [off_support _ _ hi,norm_zero]
  exact zero_le_one

theorem residual_bound (hM : M = block ω z e f) (hℓ : ℓ ≤ q)
    (hs : SingularUpdate.singular M ℓ ^ 2 ≤ b^2) :
    ∑ i ∈ inds e, ‖action ω z (embed f (projection M ℓ)) i‖^2 ≤ n*b^2 := by
  rw [inds,sum_map]
  simp_rw [act_embed _ hM]
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  have hh : ((q-ℓ:ℕ):ℝ) ≤ n := Nat.cast_le.mpr ((Nat.sub_le _ _).trans h)
  exact (projection_frobenius M hℓ).trans
    ((mul_le_mul hs hh (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _))

theorem many_projection (hM : M = block ω z e f) (hℓ : ℓ ≤ q)
    (hs : SingularUpdate.singular M ℓ ^ 2 ≤ b^2)
    (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hb : 0 < b) (hK : 1 ≤ K) (hκ : κ * exp 1 ≤ 1)
    (hbudget : Unique.charge ω ≤ K*n)
    (hex : Expansion C (inds e) (inds f) ω j κ) (hj : 0 < j)
    (hdim : 2*j ≤ q-ℓ) (hcut : b ≤ cutoff a K (n/j))
    (hC : (n:ℝ)-C.card ≤ κ/2*n) :
    Plant.SpreadProjection M ℓ f C (κ/2) b := by
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  refine transfer_set M f hb hC ?_
  refine bulk _ (off_support _) ha ha' haz hb hK hκ hbudget hex hj (by omega)
    (residual_bound hM hℓ hs) (embedded_row_norm M f ℓ) ?_ hcut
  rw [total_sq M f hℓ]
  exact_mod_cast hdim

end SpectralEdge.Spread
end
