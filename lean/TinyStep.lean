module

public import SmallSeed

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment Matrix
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C S T : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b B t : ℝ}


variable {U : Finset (Fin n)} {x : Fin n → ℂ} {w u : ℝ}

theorem tiny_step (hseed : Seed ω z R U j a B) (hu : 0 < u) (hw : u ≤ w)
    (hb : b ≤ u) (hc : Unique.charge ω ≤ K*n)
    (hx : ∀ i ∉ U, x i = 0) (he : ∑ i ∈ R, ‖action ω z x i‖ ≤ n*b)
    (hg : exp (B*(j:ℝ)^3) * ((1+(1+‖z‖)*K)*n*u) < a*w)
    (h₁ : (level (fun i => ‖x i‖) w).Nonempty)
    (h₂ : (level (fun i => ‖x i‖) w).card < j) :
    (level (fun i => ‖x i‖) w).card < (level (fun i => ‖x i‖) u).card := by
  let S := level (fun i => ‖x i‖) w
  have hsub : S ⊆ U := by
    intro i hi
    by_contra h
    have hv : w ≤ ‖x i‖ := in_level.mp hi
    rw [hx i h,norm_zero] at hv
    exact (not_lt.mpr hv) (hu.trans_le hw)
  by_contra! h
  have hsame := eq_of_subset_of_card_le (level_mono (fun i => ‖x i‖) hw) h
  have ht : ∑ i ∈ univ \ S, degree ω i ≤ K*n := by
    apply le_trans _ hc
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      zero_le_one.trans (degree_pos ω i))).trans (sum_le_sum (fun i _ => by
        change degree ω i ≤ exp (degree ω i)
        linarith [Real.add_one_le_exp (degree ω i)]))
  have hh : ∑ i ∈ R, ‖restricted ω z (univ \ S) x i‖ ≤ (1+‖z‖)*K*n*u := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => norm_nonneg _)).trans
    apply (tail_sum ω z (univ \ S) x).trans
    rw [mul_assoc (1+‖z‖) K]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+‖z‖)) hu.le)
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    have hnot := (mem_sdiff.mp hi).2
    have hu' : ‖x i‖ ≤ u :=
      (not_le.mp fun he' => hnot (by unfold S; rw [hsame]; exact in_level.mpr he')).le
    exact mul_le_mul_of_nonneg_left hu' (mul_nonneg (by positivity)
      (zero_le_one.trans (degree_pos ω i)))
  have hr := hseed S hsub h₁ h₂ w (hu.trans_le hw) x (fun _ hi => in_level.mp hi)
  refine (not_lt.mpr (hr.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))) hg
  have hrows (i) : ‖restricted ω z S x i‖ ≤
      ‖action ω z x i‖ + ‖restricted ω z (univ \ S) x i‖ := by
    have hy := norm_sub_le (action ω z x i) (restricted ω z (univ \ S) x i)
    rwa [← split_row ω z S,add_sub_cancel_right,split_row] at hy
  apply (sum_le_sum (fun i _ => hrows i)).trans
  rw [sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n (α := ℝ))]

end SpectralEdge.Spread
end
