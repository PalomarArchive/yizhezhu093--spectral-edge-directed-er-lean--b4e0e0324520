module

public import ProjectedSpread

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

variable {M : Mat p q}

theorem big_entry (M : Mat p q) (f : Fin q ↪ Fin n) (hl : ℓ < q) :
    ∃ i l, 1/(n:ℝ) ≤ ‖(embed f (projection M ℓ) i) l‖ := by
  have hqn := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hqn
  have hn : 0 < n := by omega
  have hq : 0 < q := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  haveI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  by_contra! h
  have h₁ : ∑ i, ‖embed f (projection M ℓ) i‖^2 < ∑ _i : Fin n, ∑ _l : Fin q, (1/(n:ℝ))^2 := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_lt_sum_of_nonempty univ_nonempty fun l _ =>
      pow_lt_pow_left₀ (h i l) (norm_nonneg _) (by decide)
  rw [total_sq M f hl.le] at h₁
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have h₂ : (n:ℝ)*(q*((1:ℝ)/n)^2) ≤ 1 := by
    have : (q:ℝ) ≤ n := by exact_mod_cast hqn
    field_simp
    exact this
  exact (not_lt.mpr (show (1:ℝ) ≤ ((q-ℓ:ℕ):ℝ) by exact_mod_cast (by omega : 1 ≤ q-ℓ)))
    (h₁.trans_le h₂)

end SpectralEdge.Spread
end
