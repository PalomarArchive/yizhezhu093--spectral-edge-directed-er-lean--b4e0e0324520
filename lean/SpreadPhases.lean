module

public import EndProjection
public import PlantProcess

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

variable {M : Mat p q}

open Matrix
variable {σ : Equiv.Perm (Fin n)} {T : Finset (Fin n)} {B : ℝ}

variable {u w t N : ℕ}

def walkRate (a K B : ℝ) (z : ℂ) := max (3*(2 + exponent a K * 3840)) (endRate a K B z)

theorem walkRate_pos (ha : 0 < a) (hK : 1 ≤ K) (B : ℝ) (z : ℂ) : 0 < walkRate a K B z := by
  have he := (scale_pos ha hK).2
  exact lt_of_lt_of_le (show 0 < 3*(2 + exponent a K * 3840) by positivity) (le_max_left _ _)

@[simp] theorem walkRate_star (a K B : ℝ) (z : ℂ) :
    walkRate a K B (star z) = walkRate a K B z := by simp [walkRate,endRate,loss]

theorem first_rate (ha : 0 < a) (hK : 1 ≤ K) (B : ℝ) (z : ℂ)
    (ht : t < N) (h : 0 < j) (hu : u ≤ 6*j) (hu' : 0 < u) :
    Plant.Plan.threshold n N (walkRate a K B z) t u ≤ cutoff a K (n/j) := by
  rw [Plant.Plan.threshold,if_pos ht,cutoff,exp_le_exp,neg_mul,neg_le_neg_iff]
  have hv : (u:ℝ) ≤ 6*j := by exact_mod_cast hu
  have he := (scale_pos ha hK).2
  have h₁ : Real.sqrt ((n:ℝ)/j) ≤ 3 * Real.sqrt ((n:ℝ)/u) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [← mul_assoc,mul_comm _ (3:ℝ)]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

theorem both_phases (hM : M = block ω z e f)
    (hs : SingularUpdate.singular M (q-directions u) ^ 2 < (b/1000)^2)
    (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hK : 1 ≤ K) (hκ : κ * exp 1 ≤ 1) (hbudget : Unique.charge ω ≤ K*n)
    (hex : Expansion C (inds e) (inds f) ω j κ) (hj : 0 < j)
    (hB : 0 < B) (hL : 1 ≤ log n) (hj' : (j:ℝ) ≤ log n ^ 2) (hjn : j ≤ n)
    (hseed : N ≤ t → Seed ω z (inds e) (inds f) j a B)
    (hb : b = Plant.Plan.threshold n N (walkRate a K B z) t u)
    (hC : (n:ℝ)-C.card ≤ κ/2*n) (h₁ : t < N → 4*j ≤ u) (hu : u ≤ q) (hq : 0 < q) :
    Plant.SpreadProjection M (q-directions u) f C (κ/2) b := by
  have hpos : 0 < b := by rw [hb]; exact Plant.Plan.threshold_pos _ _ _ _ _
  have hs' := hs.le.trans (show (b/1000)^2 ≤ b^2 by nlinarith)
  have hdir := directions_pos u
  by_cases ht : t < N
  · have h₀ := h₁ ht
    have h₂ : j ≤ directions u / 2 := by unfold directions; omega
    have hex' : Expansion C (inds e) (inds f) ω (directions u / 2) κ :=
      fun S hS hj' => hex S hS (h₂.trans hj')
    refine many_projection hM (Nat.sub_le _ _) hs' ha ha' haz hpos hK hκ hbudget
      hex' (by omega) (by unfold directions; omega) ?_ hC
    rw [hb]
    exact first_rate ha hK B z ht (by omega) (by unfold directions; omega) (by omega)
  refine end_projection hM (by omega) hs' ha ha' haz hpos hK hκ hbudget hex hj
    hB hL hj' hjn (hseed (le_of_not_gt ht)) ?_ hC
  rw [hb,Plant.Plan.threshold,if_neg ht,neg_mul,exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end SpectralEdge.Spread
end
