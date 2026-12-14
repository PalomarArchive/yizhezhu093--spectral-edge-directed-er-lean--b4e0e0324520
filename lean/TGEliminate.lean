import TGSide

/-! ## Elimination at a pair of coordinates -/
noncomputable section
namespace SpectralEdge.TreeGreen
open Finset Complex
open scoped ComplexConjugate

variable {r U V η t B : ℝ} {x y z F J : ℂ}

def diagonal (r U V : ℝ) := I * (Star.msg r U V : ℂ)
def off (r U V : ℝ) (z : ℂ) := -z / ((r^2+U*V:ℝ):ℂ)

lemma eliminate (hu : 0 < U) (hv : 0 < V) (hz : ‖z‖ = r)
    (h₁ : -I*(U:ℂ)*x - z*y = F)
    (h₂ : -I*(V:ℂ)*y - conj z*x = J) :
    x = diagonal r U V * F + off r U V z * J := by
  have hp : 0 < r^2 + U*V := by positivity
  have hn := ofReal_ne_zero.mpr hp.ne'
  have hid := mul_conj' z
  rw [hz] at hid
  rw [← h₁, ← h₂, diagonal, off, Star.msg, ofReal_div]
  field_simp
  rw [ofReal_add, ofReal_pow, ofReal_mul] at hn
  rw [eq_div_iff hn]
  linear_combination -x*hid + (U:ℂ)*V*x*I_sq

/-- The transfer coefficients conserve the dual budget exactly. -/
lemma split (hu : 0 < U) (hv : 0 < V) (hz : ‖z‖ = r) :
    U * ‖diagonal r U V‖^2 + V * ‖off r U V z‖^2 = Star.msg r U V := by
  have hp : 0 < r^2 + U*V := by positivity
  have hx : 0 < Star.msg r U V := div_pos hv hp
  rw [diagonal, off, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hx, norm_div, norm_neg, hz, norm_real, Real.norm_eq_abs,
    abs_of_pos hp, Star.msg]
  field_simp
  ring

lemma combine {C D : ℝ} (hu : 0 < U) (hv : 0 < V) (hz : ‖z‖ = r)
    (hf : Test F U C) (hj : Test J V D) :
    Test (diagonal r U V * F + off r U V z * J) (Star.msg r U V) (C+D) := by
  intro a ha
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 2*a)).trans
  rw [norm_mul, norm_mul]
  linarith only [hf (a * ‖diagonal r U V‖) (by positivity),
    hj (a * ‖off r U V z‖) (by positivity),
    congrArg (fun u => u*a^2) (split hu hv hz)]

def remainder (u t : ℝ) (x p : ℂ) (X : ℝ) :=
  (u:ℂ)*x + I*(X:ℂ)*(((u+t:ℝ):ℂ)*p)

/-- A single side of a row equation. The parent amplitude p is zero
on a side with no parent. The forcing f is zero away from the root. -/
theorem side {u : ℝ} {p f : ℂ}
    (he : 0 < η) (ht : 0 ≤ t) (N : ℕ) (hB : (N : ℝ) ≤ B)
    (v : ℕ → ℂ) (X C : ℕ → ℝ)
    (h : ∀ i < N, Pays η t B x (v i) (remainder (u-t) t (v i) x (X i)) (X i) (C i))
    (hrow : -I*(η:ℂ)*x - z*y + p + ∑ i ∈ range N, v i = f) :
    Test (-I*((η + ∑ i ∈ range N, X i : ℝ):ℂ)*((u:ℂ)*x) -
      z*((u:ℂ)*y) + ((u+t:ℝ):ℂ)*p - (u:ℂ)*f) (η + ∑ i ∈ range N, X i)
      (charge η t * ‖p‖^2 + charge η t * B * ‖x‖^2 + ∑ i ∈ range N, C i) := by
  have hh := collect he ht (range N) (by simpa using hB : ((range N).card:ℝ) ≤ B)
    p x v (fun i => remainder (u-t) t (v i) x (X i)) X C
    (fun i hi => h i (mem_range.mp hi))
  convert hh using 1
  simp only [remainder, sub_add_cancel, ofReal_sub, ofReal_add, ofReal_sum, ← hrow,
    sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

theorem paid {C D : ℝ} {u : ℝ} {p : ℂ} (hu : 0 < U) (hv : 0 < V) (hz : ‖z‖ = r)
    (hf : Test (-I*(U:ℂ)*((u:ℂ)*x) - z*((u:ℂ)*y) + ((u+t:ℝ):ℂ)*p) U
      (charge η t * ‖p‖^2 + charge η t * B * ‖x‖^2 + C))
    (hj : Test (-I*(V:ℂ)*((u:ℂ)*y) - conj z*((u:ℂ)*x)) V
      (charge η t * B * ‖y‖^2 + D))
    (hc : 0 ≤ charge η t * B) :
    Pays η t B p x (remainder u t x p (Star.msg r U V)) (Star.msg r U V)
      (2*charge η t*B*(‖x‖^2+‖y‖^2) + C+D) := by
  have h := combine hu hv hz hf hj
  have heq := eliminate (x := (u:ℂ)*x) (y := (u:ℂ)*y) hu hv hz rfl rfl
  rw [mul_add, add_right_comm, ← heq] at h
  intro a ha
  unfold remainder
  unfold diagonal at h
  linarith only [h a ha, mul_nonneg hc (sq_nonneg ‖y‖)]

theorem close {C : ℝ} (he : 0 < η) (hr : 0 < r) (hu : η ≤ U) (hv : 0 < V)
    (h : Test x (Star.msg r U V) C) : η * ‖x‖^2 ≤ C := by
  have h1 := (Star.msg_lt hr (he.trans_le hu) hv).le
  have h2 := (mul_le_mul_of_nonneg_left hu (Star.msg_pos hr (he.trans_le hu) hv).le).trans h1
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ η*‖x‖^2 by positivity)
  linarith only [h (η*‖x‖) (by positivity), h3]

theorem root {C D : ℝ} {w : ℂ} (he : 0 < η) (hr : 0 < r)
    (hu : 0 < U) (hv : η ≤ V) (hw : ‖w‖ = 1)
    (hf : Test (-I*(U:ℂ)*x - (r*w)*y - 1) U C)
    (hj : Test (-I*(V:ℂ)*y - conj (r*w)*x) V D) :
    η * |-(w*y).re - Star.pair r U V / r|^2 ≤ C+D := by
  have hz : ‖conj (r*w)‖ = r := by
    rw [norm_conj, norm_mul, hw, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h := combine (he.trans_le hv) hu hz hj hf
  have heq := eliminate (x := y) (y := x) (he.trans_le hv) hu hz rfl rfl
  simp only [starRingEnd_apply, star_star] at heq
  rw [mul_sub (off _ _ _ _) _ 1, mul_one, ← add_sub_assoc] at h
  simp only [starRingEnd_apply] at h
  rw [← heq] at h
  change Test (y - off r V U (conj (r*w))) (Star.msg r V U) (D+C) at h
  have h₀ := close he hr hv hu h
  have he1 : w * off r V U (conj (r*w)) = -((Star.pair r U V / r:ℝ):ℂ) := by
    have hv' := he.trans_le hv
    have hp := ofReal_ne_zero.mpr (show 0 < r^2+U*V by positivity).ne'
    rw [ofReal_add, ofReal_pow, ofReal_mul] at hp
    have hr' := ofReal_ne_zero.mpr hr.ne'
    rw [off, mul_comm V U, map_mul, conj_ofReal, ← mul_div_assoc, mul_neg,
      mul_left_comm, mul_conj', hw, ofReal_one, one_pow, mul_one, neg_div,
      ofReal_div, Star.pair, ofReal_div, ofReal_pow]
    field_simp [hp, hr']
    ring
  have h₁ := abs_re_le_norm (w * (y - off r V U (conj (r*w))))
  rw [norm_mul, hw, one_mul, mul_sub, he1, sub_neg_eq_add, add_re, ofReal_re] at h₁
  rw [show -(w*y).re - Star.pair r U V / r = -((w*y).re + Star.pair r U V / r) by ring,
    abs_neg, add_comm C D]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) he.le).trans h₀

end SpectralEdge.TreeGreen
end
