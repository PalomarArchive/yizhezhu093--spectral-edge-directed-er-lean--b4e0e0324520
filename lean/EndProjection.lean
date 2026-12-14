module

public import ProjectEntry
public import SeedPrice
public import SeedGrow

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

variable {M : Mat p q}

variable {B : ℝ}

theorem scalar_action (v : Fin n → H q) (l : Fin q) (i : Fin n) :
    ‖action ω z (fun h => v h l) i‖ ≤ ‖action ω z v i‖ := by
  let L : H q →L[ℂ] ℂ := EuclideanSpace.proj l
  have he : action ω z (fun h => v h l) i = L (action ω z v i) := by
    simp only [action,map_sub,map_sum,map_smul,apply_ite L,map_zero]
    rfl
  rw [he]
  exact PiLp.norm_apply_le (action ω z v i) l

theorem end_projection (hM : M = block ω z e f) (hℓ : ℓ < q)
    (hs : SingularUpdate.singular M ℓ ^ 2 ≤ b^2)
    (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hb : 0 < b) (hK : 1 ≤ K) (hκ : κ * exp 1 ≤ 1)
    (hbudget : Unique.charge ω ≤ K*n)
    (hex : Expansion C (inds e) (inds f) ω j κ) (hj : 0 < j)
    (hB : 0 < B) (hL : 1 ≤ log n) (hj' : (j:ℝ) ≤ log n ^ 2) (hjn : j ≤ n)
    (hseed : Seed ω z (inds e) (inds f) j a B)
    (hcut : b ≤ exp (-(endRate a K B z * Real.sqrt n)))
    (hC : (n:ℝ)-C.card ≤ κ/2*n) :
    Plant.SpreadProjection M ℓ f C (κ/2) b := by
  let v := embed f (projection M ℓ)
  obtain ⟨i,l,hi⟩ := big_entry M f hℓ
  let t := b * exp (exponent a K * log ((n:ℝ)/j)^5)
  have hres := residual_bound hM hℓ.le hs
  have hsum : ∑ h ∈ inds e, ‖action ω z (fun u => v u l) h‖ ≤ n*b :=
    (sum_le_sum (fun h _ => scalar_action v l h)).trans (from_squared _ hb hres)
  have ht : b ≤ t := by
    have hlog := Real.log_nonneg ((one_le_div (by positivity : 0 < (j:ℝ))).mpr
      (show (j:ℝ) ≤ n by exact_mod_cast hjn))
    have he := (scale_pos ha hK).2
    exact le_mul_of_one_le_right hb.le (one_le_exp_iff.mpr (by positivity))
  have hg := seed_grow (x := fun u => v u l) hseed hb hbudget
    (by intro h hh; simp [v,off_support _ h hh]) hsum
    (ratio_ge ha hK hB hL z j) (ratio_gt ha (hj.trans_le hjn) B j z) ht
    ⟨i,(start_price ha hK hB hL hj hj' hcut).trans hi⟩
  refine transfer_set M f hb hC ?_
  refine many v (off_support _) ha ha' haz hb hK hκ hbudget hex hj hres t
    (hg.trans (card_le_card ?_)) le_rfl
  intro h hh
  exact in_level.mpr ((in_level.mp hh).trans (PiLp.norm_apply_le (v h) l))

end SpectralEdge.Spread
end
