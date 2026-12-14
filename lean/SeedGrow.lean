module

public import TinyStep

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment Matrix
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C S T : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b B t : ℝ}


variable {U : Finset (Fin n)} {x : Fin n → ℂ}

theorem seed_grow (hseed : Seed ω z R U j a B) (hb : 0 < b)
    (hc : Unique.charge ω ≤ K*n) (hx : ∀ i ∉ U, x i = 0)
    (he : ∑ i ∈ R, ‖action ω z x i‖ ≤ n*b)
    (hs : 1 ≤ D)
    (hD : exp (B*(j:ℝ)^3) * ((1+(1+‖z‖)*K)*n) < a*D)
    (h : b ≤ t) (hi : ∃ i, t*D^j ≤ ‖x i‖) :
    j ≤ (level (fun i => ‖x i‖) t).card := by
  have hd : 0 < D := zero_lt_one.trans_le hs
  have ht := hb.trans_le h
  let y i := ‖x i‖
  have hl (m : ℕ) : t ≤ t*D^m := le_mul_of_one_le_right ht.le (one_le_pow₀ hs)
  have hh (k : ℕ) (hk : k ≤ j) : min (k+1) j ≤ (level y (t*D^(j-k))).card := by
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      obtain ⟨i,hi⟩ := hi
      exact le_trans (min_le_left _ _) (card_pos.mpr ⟨i,in_level.mpr hi⟩)

    | succ k ih =>
      have hk' : k ≤ j := by omega
      have h₁ := ih hk'
      let u := t*D^(j-(k+1))
      have hu : 0 < u := ht.trans_le (hl _)
      have hw : u ≤ t*D^(j-k) := by
        apply mul_le_mul_of_nonneg_left _ ht.le
        exact pow_le_pow_right₀ hs (by omega)
      have hm := card_le_card (level_mono y hw)
      by_cases hjk : (level y (t*D^(j-k))).card < j
      · have hg : exp (B*(j:ℝ)^3) * ((1+(1+‖z‖)*K)*n*u) < a*(t*D^(j-k)) := by
          have ht' : t*D^(j-k) = D*u := by
            rw [show j-k=j-(k+1)+1 by omega,pow_succ]
            unfold u
            ring
          rw [ht',← mul_assoc a D u,← mul_assoc (exp _) _ u]
          exact mul_lt_mul_of_pos_right hD hu
        have hne : (level y (t*D^(j-k))).Nonempty := card_pos.mp (by omega)
        have he' : (level y (t*D^(j-k))).card < (level y u).card :=
          tiny_step hseed hu hw (h.trans (hl _)) hc hx he hg hne hjk
        change min (k+1+1) j ≤ (level y u).card
        omega
      · change min (k+1+1) j ≤ (level y u).card
        omega
  simpa only [Nat.sub_self,pow_zero,mul_one,min_eq_right (Nat.le_succ j)] using hh j le_rfl

end SpectralEdge.Spread
end
