module

public import Bernoulli

/-! A uniform atom estimate for a biased binomial. Starting from any k
at or below the mean, compare with a short string of nearby probabilities
on its right. Reflection handles k above the mean. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SmallBall
open Finset
variable {n k : ℕ} {q t : ℝ}

def term (n : ℕ) (q : ℝ) (k : ℕ) :=
  (n.choose k : ℝ) * q^k * (1-q)^(n-k)

theorem nonneg (n k : ℕ) (hq : 0 < q) (hq' : q < 1) : 0 ≤ term n q k := by
  have := sub_pos.mpr hq'
  unfold term
  positivity

theorem recurrence (h : k < n) (q : ℝ) :
    term n q (k+1) * (((k:ℝ)+1)*(1-q)) = term n q k * (((n:ℝ)-k)*q) := by
  have hb : (n.choose (k+1) : ℝ) * (k+1 : ℝ) = n.choose k * ((n:ℝ)-k) := by
    have h₁ := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h.le] at h₁
    exact h₁
  unfold term
  rw [show (1-q)^(n-k) = (1-q)^(n-(k+1))*(1-q) by
        rw [← pow_succ, show n-(k+1)+1=n-k by omega], pow_succ]
  linear_combination (q^k*q*(1-q)^(n-(k+1))*(1-q)) * hb

theorem step {j : ℕ} (hq : 0 < q) (hq' : q < 1) (ht : 1 ≤ t)
    (ht' : t^2 ≤ 2*(n:ℝ)*q*(1-q)) (hk : (k:ℝ) ≤ n*q) (hj : (j:ℝ)+1 ≤ t/4) :
    term n q (k+j) * (1-1/t) ≤ term n q (k+j+1) := by
  have ht₀ : 0 < t := by linarith
  have hq₀ := sub_pos.mpr hq'
  have hp : 0 ≤ 1-1/t := sub_nonneg.mpr (one_div_le_one_div_of_le one_pos ht |>.trans_eq
    (one_div_one : (1:ℝ)/1 = 1))
  have hbig : t/4 ≤ n*(1-q) := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg (1-q))]
  have hr : k+j < n := by
    have : (k:ℝ) + j + 1 ≤ n := by linarith
    exact_mod_cast this
  have ha : (1-1/t) * (((k+j:ℕ):ℝ)+1) * (1-q) ≤ ((n:ℝ)-(k+j:ℕ))*q := by
    push_cast
    calc
      _ ≤ (1-1/t) * ((n:ℝ)*q+j+1) * (1-q) := by gcongr
      _ ≤ ((n:ℝ)-(n*q+j))*q := by
        have hu := mul_le_mul_of_nonneg_left hj ht₀.le
        have hv := mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) hq₀.le
        field_simp
        nlinarith [mul_pos ht₀ hq]
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (((k+j:ℕ):ℝ)+1)*(1-q) by positivity)
  rw [recurrence hr]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ha (nonneg n (k+j) hq hq')

end SpectralEdge.SmallBall
end
