module

public import SpreadRows

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R C U : Finset (Fin n)}
  {ω : Ω n} {z : ℂ} {b κ : ℝ} {j : ℕ}

def inside (C R S : Finset (Fin n)) (ω : Ω n) := rows C S ω ∩ R

def Expansion (C R U : Finset (Fin n)) (ω : Ω n) (j : ℕ) (κ : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S ⊆ U → j ≤ S.card → (S.card:ℝ) ≤ κ*n →
    (S.card:ℝ)/(2*(log ((n:ℝ)/S.card))^2) ≤ (inside C R S ω).card

theorem forced (v : Fin n → E) (hvU : ∀ i ∉ U, v i = 0)
    (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hb : 0 < b) (hex : Expansion C R U ω j κ)
    (he : ∑ i ∈ R, ‖action ω z v i‖ ≤ n*b) :
    Forces (fun i => ‖v i‖) (degree ω) a b κ j := by
  intro S t ht hj hs hv
  let I := inside C R S ω
  have hI : I ⊆ R := inter_subset_right
  have hh : ∑ i ∈ I, ‖action ω z v i‖ ≤ n*b :=
    (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => norm_nonneg _)).trans he

  have hsu : S ⊆ U := by
    intro i hi
    by_contra h
    have h' := hv _ hi
    simp only [hvU i h,norm_zero] at h'
    exact (not_lt.mpr h') ht
  have hrow : ∑ i ∈ I, (1+‖z‖)*a*t ≤
      ∑ i ∈ I, (‖action ω z v i‖ + ‖restricted ω z (univ \ S) v i‖) := by
    refine sum_le_sum fun i hi => ?_
    have hh' := witness_row (mem_inter.mp hi).1 ha' haz ht v hv
    apply hh'.trans
    have hx := norm_sub_le (action ω z v i) (restricted ω z (univ \ S) v i)
    rwa [← split_row ω z S,add_sub_cancel_right,split_row] at hx
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hrow
  have hcol := (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun i _ _ => norm_nonneg (restricted ω z (univ \ S) v i))).trans (tail_sum ω z _ v)
  simp_rw [mul_assoc (1+‖z‖),← mul_sum] at hcol
  apply le_of_mul_le_mul_left _ (show 0 < 1+‖z‖ by positivity)
  have hx := mul_le_mul_of_nonneg_right (hex S hsu hj hs)
    (show 0 ≤ (1+‖z‖)*a*t by positivity)
  change _ ≤ (I.card:ℝ) * _ at hx
  linarith only [hx,hrow,hh,hcol,show 0 ≤ ‖z‖*(n*b) by positivity]

end SpectralEdge.Spread
end
