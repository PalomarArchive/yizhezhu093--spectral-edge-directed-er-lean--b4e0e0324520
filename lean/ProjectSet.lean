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

theorem transfer_set (M : Mat p q) (f : Fin q ↪ Fin n) (hb : 0 < b)
    (hC : (n:ℝ) - C.card ≤ κ/2*n)
    (h : κ*n < ((level (fun i => ‖embed f (projection M ℓ) i‖) b).card:ℝ)) :
    ∃ J : Finset (Fin q), κ/2*n ≤ (J.card:ℝ) ∧
      (∀ i ∈ J, f i ∈ C) ∧ (∀ i ∈ J, b^2 ≤ energy (projection M ℓ i)) := by
  let T := level (fun i => ‖embed f (projection M ℓ) i‖) b
  let J := univ.filter (fun i => f i ∈ T ∩ C)
  have hsub : T ∩ C ⊆ J.map f := by
    intro i hi
    have hmem : i ∈ inds f := by
      by_contra hne
      have he : b ≤ ‖embed f (projection M ℓ) i‖ := in_level.mp (mem_inter.mp hi).1
      rw [off_support _ _ hne,norm_zero] at he
      exact not_le.mpr hb he
    obtain ⟨k,_,rfl⟩ := mem_map.mp hmem
    exact mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  refine ⟨J,?_,fun i hi => (mem_inter.mp (mem_filter.mp hi).2).2,?_⟩
  · have h₁ := card_le_card hsub
    rw [card_map] at h₁
    have h₂ := card_union_add_card_inter T C
    have h₃ : (T ∪ C).card ≤ n := by simpa using card_le_univ (T ∪ C)
    have h₄ : (T.card:ℝ)+C.card ≤ (n:ℝ)+J.card :=
      by exact_mod_cast (show T.card+C.card ≤ n+J.card by omega)
    change κ*n < (T.card:ℝ) at h
    linarith
  · intro i hi
    rw [← embedded_sq f (projection M ℓ) i]
    exact pow_le_pow_left₀ hb.le (in_level.mp (mem_inter.mp (mem_filter.mp hi).2).1) _

end SpectralEdge.Spread
end
