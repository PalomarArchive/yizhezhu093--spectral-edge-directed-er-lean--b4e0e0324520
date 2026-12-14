module

public import SpreadForce
public import UniquePlus

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique
variable {R C T S : Finset (Fin n)} {ω : Ω n} {κ : ℝ} {j : ℕ} {h : Fin n}

theorem all_inside (hC : C ⊆ R) (hS : S ⊆ R) :
    inside C R S ω = rows C S ω :=
  inter_eq_left.mpr (fun _ hi => union_subset hC hS (mem_filter.mp hi).1)

theorem lose_one (hC : C ⊆ R) (hS : S ⊆ insert h R) :
    ((rows C S ω).card:ℝ) ≤ (inside C R S ω).card + (1:ℝ) := by
  have hm : rows C S ω ⊆ insert h (inside C R S ω) := by
    intro i hi
    by_cases he : i = h
    · exact mem_insert.mpr (Or.inl he)
    have hx := mem_union.mp (mem_filter.mp hi).1
    exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hi,hx.elim (fun h => hC h)
      (fun h => (mem_insert.mp (hS h)).resolve_left he)⟩))
  exact_mod_cast (card_le_card hm).trans (card_insert_le _ _)

theorem square (hC : C ⊆ R) (hg : good C j κ ω) :
    Expansion C R R ω j κ := by
  intro S hS hj hk
  rw [all_inside hC hS]
  have h := hg S hj hk
  unfold threshold at h
  rw [mul_comm (2:ℝ),← div_div]
  linarith [Nat.cast_nonneg (α := ℝ) (rows C S ω).card]

theorem rectangular (hC : C ⊆ R) (hg : goodPlus C j κ ω) :
    Expansion C R (insert h R) ω j κ := by
  intro S hS hj hk
  have h₁ := hg S hj hk
  unfold threshold at h₁
  rw [mul_comm (2:ℝ),← div_div]
  linarith [lose_one (ω := ω) hC hS,Nat.cast_nonneg (α := ℝ) (inside C R S ω).card]

theorem last_rectangular (hC : C ⊆ R) (hh : h ∈ T) (hg : good C j κ ω)
    (ha : anchored C T κ ω) :
    Expansion C R (insert h R) ω j κ := by
  intro S hS hj hk
  by_cases h₀ : h ∈ S
  · obtain ⟨i,hi,hih⟩ := ha h hh S h₀ hk
    have hu : i ∈ R := (mem_union.mp (mem_filter.mp hi).1).elim (fun h => hC h)
      (fun hu => (mem_insert.mp (hS hu)).resolve_left hih)
    have hi' : 1 ≤ (inside C R S ω).card :=
      card_pos.mpr ⟨i, mem_inter.mpr ⟨hi,hu⟩⟩
    have h₁ := hg S hj hk
    unfold threshold at h₁
    rw [mul_comm (2:ℝ),← div_div]
    linarith [lose_one (ω := ω) hC hS, show (1:ℝ) ≤ (inside C R S ω).card by exact_mod_cast hi']
  exact square hC hg S (fun i hi => (mem_insert.mp (hS hi)).resolve_left
    (fun he => h₀ (he ▸ hi))) hj hk

end SpectralEdge.Spread
end
