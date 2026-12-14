module

public import SpreadIter

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

variable {j : ℕ} {b κ t : ℝ} {x d : Fin n → ℝ}

/-- Nontrivial approximate solutions have many large coordinates.
Starting with j coordinates, each step either reaches a linear size
or increases their number; the decrease of the threshold telescopes. -/
theorem spread (ha : 0 < a) (ha' : a ≤ 1) (hK : 1 ≤ K) (hb : 0 < b)
    (hκ : κ * exp 1 ≤ 1) (hd : ∀ i, 0 ≤ d i) (hbudget : ∑ i, exp (d i) ≤ K*n)
    (hf : Forces x d a b κ j) (hj : 0 < j) (hs : j ≤ (level x t).card)
    (ht : large n j a K b t) :
    κ*n < ((level x b).card:ℝ) := by
  classical
  let F := (range (n+1)).filter (fun k => ∃ u : ℝ,
    k = (level x u).card ∧ large n k a K b u)
  have hbnd (u : ℝ) : (level x u).card ≤ n := by simpa using card_le_univ (level x u)
  have h₀ : (level x t).card ∈ F :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbnd _)),
      t, rfl, large_mono ha hK hb hj hs (hbnd _) ht⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image F id ⟨_,h₀⟩
  obtain ⟨v,rfl,hv⟩ := (mem_filter.mp hk).2
  have hjv : j ≤ (level x v).card := hs.trans (hm _ h₀)
  have hkv : κ*n < ((level x v).card:ℝ) := by
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := advance ha ha' hK hb hκ hd hbudget hf hj hjv h hv
    exact (not_lt.mpr (hm _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hbnd w)), w, rfl, hw'⟩))) hw
  have hlog := Real.log_nonneg ((one_le_div
    (Nat.cast_pos.mpr (hj.trans_le hjv) : (0:ℝ) < (level x v).card)).mpr
    (Nat.cast_le.mpr (hbnd v)))
  have hle : b ≤ v := (le_mul_of_one_le_right hb.le
    (Real.one_le_exp_iff.mpr (mul_nonneg (scale_pos ha hK).2.le (pow_nonneg hlog 5)))).trans hv
  exact hkv.trans_le (Nat.cast_le.mpr (card_le_card (level_mono x hle)))

end SpectralEdge.Spread
end
