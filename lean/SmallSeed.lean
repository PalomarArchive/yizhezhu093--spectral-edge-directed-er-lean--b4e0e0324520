module

public import SmallPrincipal

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment Matrix
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C S T : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b B t : ℝ}


variable {U : Finset (Fin n)}

/-- Controls even sets smaller than the expansion threshold. -/
def Seed (ω : Ω n) (z : ℂ) (R U : Finset (Fin n)) (j : ℕ) (a B : ℝ) :=
  ∀ S ⊆ U, S.Nonempty → S.card < j → ∀ t : ℝ, 0 < t →
    ∀ x : Fin n → ℂ, (∀ i ∈ S, t ≤ ‖x i‖) →
    a*t ≤ exp (B * (j:ℝ)^3) * ∑ i ∈ R, ‖restricted ω z S x i‖

theorem seed_square (hsep : Sep z B) (hB : 0 < B) (ha : a ≤ 1) :
    Seed ω z R R j a B := by
  intro S hS hne hs t ht x hx
  obtain ⟨i,hi⟩ := hne
  apply (mul_le_of_le_one_left ht.le ha).trans
  apply (hx i hi).trans
  apply (principal_bound hsep ω x i hi).trans
  refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => norm_nonneg _)
    (sum_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le
  gcongr

theorem seed_rect (hsep : Sep z B) (hB : 0 < B) (ha : a ≤ 1)
    (haz : a ≤ ‖z‖) (hC : C ⊆ R) {h : Fin n} (hh : h ∈ T)
    (han : anchored C T κ ω) (hj : (j:ℝ) ≤ κ*n) :
    Seed ω z R (insert h R) j a B := by
  intro S hS hne hs t ht x hx
  by_cases hin : h ∈ S
  · obtain ⟨i,hi,hi'⟩ := han h hh S hin ((Nat.cast_le.mpr hs.le).trans hj)
    have hR : i ∈ R := (mem_union.mp (mem_filter.mp hi).1).elim
      (fun hi => hC hi) (fun hi => (mem_insert.mp (hS hi)).resolve_left hi')
    exact (witness_row hi ha haz ht x hx).trans
      ((single_le_sum (f := fun i => ‖restricted ω z S x i‖)
        (fun _ _ => norm_nonneg _) hR).trans (le_mul_of_one_le_left
        (sum_nonneg fun _ _ => norm_nonneg _) (one_le_exp_iff.mpr (by positivity))))
  exact seed_square hsep hB ha S (fun i hi => (mem_insert.mp (hS hi)).resolve_left
    (fun he => hin (he ▸ hi))) hne hs t ht x hx

end SpectralEdge.Spread
end
