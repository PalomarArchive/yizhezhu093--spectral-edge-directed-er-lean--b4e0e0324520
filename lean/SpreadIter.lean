module

public import SpreadCount
public import SpreadGain
public import SpreadTail

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

variable {j : ℕ} {b κ t : ℝ} {x d : Fin n → ℝ}

def large (n k : ℕ) (a K b t : ℝ) :=
  b * exp (exponent a K * log ((n:ℝ)/k)^5) ≤ t

theorem large_mono {i j : ℕ} (ha : 0 < a) (hK : 1 ≤ K) (hb : 0 < b)
    (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n) (h : large n i a K b t) :
    large n j a K b t := by
  have h₁ : 0 < (i:ℝ) := by positivity
  have h₂ : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h₃ : 0 < (j:ℝ) := h₁.trans_le h₂
  have h₄ : 0 < (n:ℝ) := h₃.trans_le (by exact_mod_cast hj)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (scale_pos ha hK).2.le
  exact (show Odd (5:ℕ) from by decide).strictMono_pow.monotone
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left h₄.le h₁ h₂))

theorem advance (ha : 0 < a) (ha' : a ≤ 1) (hK : 1 ≤ K) (hb : 0 < b)
    (hκ : κ * exp 1 ≤ 1) (hd : ∀ i, 0 ≤ d i) (hbudget : ∑ i, exp (d i) ≤ K*n)
    (hf : Forces x d a b κ j) (hj : 0 < j) (hs : j ≤ (level x t).card)
    (hc : ((level x t).card:ℝ) ≤ κ*n) (ht : large n (level x t).card a K b t) :
    ∃ u : ℝ, (level x t).card < (level x u).card ∧ large n (level x u).card a K b u := by
  let k : ℝ := (level x t).card
  let L := log (n/k)
  let D := rate a K * L
  have h₀ := (scale_pos ha hK).1
  have hk : 0 < k := Nat.cast_pos.mpr (hj.trans_le hs)
  have hn : 0 < n := (hj.trans_le hs).trans_le (by simpa using card_le_univ (level x t))
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (n:ℝ)/k)).mpr
    rw [le_div_iff₀ hk,mul_comm]
    exact (mul_le_mul_of_nonneg_right hc (exp_pos 1).le).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg n (α := ℝ))])
  have hL' : 0 < L := by linarith
  have hD : 0 < D := mul_pos h₀ hL'
  have hte : b * exp (exponent a K * L^5) ≤ t := ht
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) hte
  have he : D ≤ exponent a K * L^5 := by
    have hr : 1 ≤ rate a K := by linarith [rate_ge ha hK]
    have hh : rate a K ≤ exponent a K := by
      unfold exponent
      rw [le_div_iff₀ ha]
      nlinarith
    exact mul_le_mul hh (le_self_pow₀ hL (by decide)) hL'.le (scale_pos ha hK).2.le
  have hbs : b ≤ t * exp (-D) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hb.le).trans hte
  let u := t * exp (-D)
  let m : ℝ := (level x u).card
  have hw := hf (level x t) t ht₀ hs hc (fun _ hi => in_level.mp hi)
  have hnxt : a*k ≤ 64*rate a K*L^3*(m-k) :=
    count_gain ha ht₀ hK hk hL rfl hbs
      (hw.trans (add_le_add le_rfl (tail_bound x d hd hbudget ht₀ hD.le)))
  have hkm : k < m := by
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 64*rate a K*L^3 by positivity) (sub_nonpos.mpr h)))
      ((mul_pos ha hk).trans_le hnxt)
  have hm : 0 < m := hk.trans hkm
  have hlog : log (n/m) = L - log (m/k) := by
    unfold L
    rw [Real.log_div (by positivity) hm.ne',Real.log_div (by positivity) hk.ne',
      Real.log_div hm.ne' hk.ne']
    ring
  have hg := shift_gain hk hL ha ha' hK hnxt
  refine ⟨u, Nat.cast_lt.mp hkm, ?_⟩
  change b * exp (exponent a K * log (n/m)^5) ≤ t * exp (-D)
  apply le_trans _ (mul_le_mul_of_nonneg_right hte (exp_pos (-D)).le)
  rw [mul_assoc, ← exp_add, hlog]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold D; linarith)) hb.le

end SpectralEdge.Spread
end
