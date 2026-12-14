module

public import SVBudget

/-! ## Paying for large row and column norms by telescoping energy -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {m n r w : ℕ} {T L e D : ℝ}

def charge (T : ℝ) (N : Mat (n+1) (n+1)) := (energy (column N) + energy (N 0)) / T

theorem charge_nonneg (hT : 0 ≤ T) (N : Mat (n+1) (n+1)) : 0 ≤ charge T N :=
  div_nonneg (add_nonneg (energy_nonneg _) (energy_nonneg _)) hT

theorem expose_energy (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) :
    ∑ i, energy (expose M Y X i) = ∑ i, energy (M i) + (energy Y + energy X) := by
  rw [Fin.sum_univ_succ]
  have h (i : Fin n) : energy (expose M Y X i.succ) =
      Complex.normSq (Y i) + energy (M i) := by
    rw [energy,Fin.sum_univ_succ]
    simp only [expose_succ_zero,expose_succ_succ,energy]
  have hz : expose M Y X 0 = X := funext fun j => expose_zero M Y X j
  simp_rw [h,hz]
  rw [sum_add_distrib, ← energy]
  ring

theorem charge_step (T : ℝ) (M : Mat n n) (N : Mat (n+1) (n+1))
    (h : N.submatrix Fin.succ Fin.succ = M) :
    charge T N = (∑ i, energy (N i)) / T - (∑ i, energy (M i)) / T := by
  have he : expose M (column N) (N 0) = N := by rw [← h]; exact expose_submatrix N
  have hh := expose_energy M (column N) (N 0)
  rw [he] at hh
  rw [charge, hh, ← sub_div, add_sub_cancel_left]

theorem charge_sum (hT : 0 ≤ T) (M : ∀ t : ℕ, Mat (m+t) (m+t))
    (N : ℕ) (h : ∀ t < N, (M (t+1)).submatrix Fin.succ Fin.succ = M t) :
    (∑ t ∈ range N, charge T (M (t+1))) ≤ (∑ i, energy (M N i)) / T := by
  let f (t : ℕ) := (∑ i, energy (M t i)) / T
  have he (t : ℕ) (ht : t ∈ range N) : charge T (M (t+1)) = f (t+1) - f t :=
    charge_step T _ _ (h t (mem_range.mp ht))
  rw [sum_congr rfl he, sum_range_sub]
  exact sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => energy_nonneg _) hT)

private theorem debit (hT : 0 < T) (hL : 0 ≤ L) {u v : ℝ} (hu : 0 ≤ u)
    (hv : v ≤ u + L) (hd : T + L ≤ Real.exp D * e) :
    v ≤ Real.exp (D + u / T) * e := by
  rw [Real.exp_add,mul_right_comm]
  apply hv.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u / T))
    (add_nonneg hT.le hL))
  rw [mul_add,add_mul,mul_div_cancel₀ _ hT.ne',mul_one]
  linarith only [hT,mul_nonneg hL (div_nonneg hu hT.le)]

theorem charge_budget (M : Mat n n) (N : Mat (n+1) (n+1)) (hT : 0 < T) (hL : 0 ≤ L)
    (hd : T + L ≤ Real.exp D * e)
    (hs : (if r = 0 then singular (addCol M (column N)) (n-w)
      else singular M (n-r-w)) ^ 2 ≤ L) :
    budget M (column N) (N 0) w r (D + charge T N) e := by
  unfold budget charge
  split at hs
  next he =>
    rw [if_pos he]
    exact debit hT hL (add_nonneg (energy_nonneg _) (energy_nonneg _))
      (add_le_add (le_add_of_nonneg_left (energy_nonneg _)) hs) hd
  next he =>
    rw [if_neg he]
    refine debit hT hL (add_nonneg (energy_nonneg _) (energy_nonneg _))
      (add_le_add ?_ hs) hd
    exact max_le (le_add_of_nonneg_right (energy_nonneg _)) (le_add_of_nonneg_left (energy_nonneg _))

/-- One bound on the old Frobenius norm handles the ordinary case
and the offset-zero case (where interlacing costs one index). -/
theorem denominator (M : Mat n n) (Y : Vec n) (hw : 0 < w) (hr : r+w < n)
    (hf : ∑ i, energy (M i) ≤ ((n-r-w : ℕ):ℝ) * L) :
    (if r = 0 then singular (addCol M Y) (n-w) else singular M (n-r-w)) ^ 2 ≤ L := by
  let i := n-r-w-1
  have hi : i < n := by unfold i; omega
  have hb := (singular_sum_bound M hi).trans hf
  have hx : ((n-r-w : ℕ):ℝ) = (i:ℝ)+1 := by
    exact_mod_cast (show n-r-w = i+1 by unfold i; omega)
  rw [hx] at hb
  apply le_trans _ (le_of_mul_le_mul_left hb (by positivity : 0 < (i:ℝ)+1))
  split
  next he =>
    rw [show n-w = i+1 by unfold i; omega]
    exact pow_le_pow_left₀ (singular_nonneg _ _) (interlace_col M Y i).1 2
  next he =>
    exact pow_le_pow_left₀ (singular_nonneg _ _) (singular_antitone M (Nat.sub_le _ _)) 2

theorem charged_success (M : Mat n n) (N : Mat (n+1) (n+1)) (hw : 0 < w) (hr : r+w < n)
    (hT : 0 < T) (hL : 0 ≤ L) (hd : T + L ≤ Real.exp D * e)
    (hf : ∑ i, energy (M i) ≤ ((n-r-w : ℕ):ℝ) * L)
    (hc : columnTest M (column N) r e) (ht : rowTest M (column N) (N 0) r e) :
    success M (column N) (N 0) w r (D + charge T N) :=
  success_of_tests (by omega) (charge_budget M N hT hL hd
    (denominator M _ hw hr hf)) hc ht

end SpectralEdge.SingularUpdate
end
