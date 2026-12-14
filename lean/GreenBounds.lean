module

public import BlockGreen

/-!
# Uniform resolvent and derivative bounds

The squared Euclidean norm of (H−iηI)v is ‖Hv‖² + η²‖v‖². The
resolvent identity thus bounds the change of each paired entry by
the shift increment divided by η². No factor depending on n is lost
when these entries are averaged.
-/

@[expose] public section

namespace SpectralEdge.BlockGreen
open Matrix Jacobi
noncomputable section

variable {n : ℕ} {η : ℝ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ
local notation "Big" => Matrix (Doubled n) (Doubled n) ℂ
local notation "Vec" => Doubled n → ℂ

def energy (v : Vec) := ∑ i, ‖v i‖^2

theorem energy_nonneg (v : Vec) : 0 ≤ energy v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_coord (v : Vec) (i : Doubled n) : ‖v i‖^2 ≤ energy v :=
  Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem energy_unit (i : Doubled n) :
    energy (Pi.single i (1:ℂ)) = 1 := by
  rw [energy, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

private theorem energy_dot (v : Vec) : (energy v : ℂ) = star v ⬝ᵥ v := by
  simp [energy, dotProduct, Complex.star_def, Complex.conj_mul']

private theorem energy_mul (M : Big) (v : Vec) :
    (energy (M *ᵥ v) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [energy_dot, ← mulVec_mulVec]
  conv_rhs => rw [dotProduct_mulVec, vecMul_conjTranspose, star_star]

theorem energy_base (B : Sq) (η : ℝ) (v : Vec) :
    energy (base B η *ᵥ v) = energy (H B *ᵥ v) + η^2 * energy v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, energy_mul,
    energy_mul, energy_dot, square, H_self, Matrix.add_mulVec, Matrix.smul_mulVec,
    one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem energy_scalar (a : ℂ) (v : Vec) :
    energy (H (a • (1:Sq)) *ᵥ v) = ‖a‖^2 * energy v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, energy_mul, energy_dot, H_scalar_square,
    Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

theorem energy_inverse (B : Sq) (hη : 0 < η) (v : Vec) :
    η^2 * energy (G B η *ᵥ v) ≤ energy v := by
  have h := energy_base B η (G B η *ᵥ v)
  rw [mulVec_mulVec, mul_G _ hη, one_mulVec] at h
  exact (le_add_of_nonneg_left (energy_nonneg _)).trans_eq h.symm

theorem entry_bound (B : Sq) (hη : 0 < η) (i j : Doubled n) :
    ‖G B η i j‖ ≤ 1 / η := by
  rw [le_div_iff₀ hη, mul_comm]
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, one_pow]
  let e : Vec := Pi.single j (1:ℂ)
  have h := (mul_le_mul_of_nonneg_left (energy_coord (G B η *ᵥ e) i)
    (sq_nonneg η)).trans (energy_inverse B hη e)
  simpa only [e, energy_unit, Matrix.mulVec_single_one, Matrix.col_apply] using h

theorem entry_lipschitz (A : Sq) (z u : ℂ) (hη : 0 < η) (i j : Doubled n) :
    ‖G (A - z • 1) η i j - G (A - u • 1) η i j‖ ≤ ‖z-u‖ / η^2 := by
  let B := A - z • (1:Sq)
  let C := A - u • (1:Sq)
  let e : Vec := Pi.single j (1:ℂ)
  let v := G C η *ᵥ e
  let x := H ((z-u) • (1:Sq)) *ᵥ v
  have hx : η^2 * energy x ≤ ‖z-u‖^2 := by
    unfold x
    rw [energy_scalar, mul_left_comm]
    have h : η^2 * energy v ≤ 1 :=
      (energy_inverse C hη e).trans_eq (energy_unit _)
    exact mul_le_of_le_one_right (sq_nonneg _) h
  have he : η^2 * energy (G B η *ᵥ x) ≤ energy x := energy_inverse B hη x
  have hh := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (energy_coord (G B η *ᵥ x) i)
      (sq_nonneg η)).trans he) (sq_nonneg η)).trans hx
  have hid : G B η *ᵥ x = (G B η - G C η) *ᵥ e := by
    rw [show G B η - G C η = _ from resolvent_identity A z u hη]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [hid, show e = Pi.single j (1:ℂ) from rfl, Matrix.mulVec_single_one,
    ← mul_assoc, ← sq, ← mul_pow] at hh
  rw [le_div_iff₀ (sq_pos_of_pos hη), mul_comm]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hh

/-- One paired entry of the finite resolvent, projected onto the radial
direction. No expectation or normalized trace is used in this definition. -/
def paired (A : Sq) (w : ℂ) (η r : ℝ) (i : Fin n) : ℝ :=
  -(w * G (A - ((r:ℂ)*w) • 1) η (Sum.inr i) (Sum.inl i)).re

theorem radial_average (A : Sq) (w : ℂ) (r : ℝ) (hη : 0 < η) :
    radial A w η r = (∑ i, paired A w η r i) / n := by
  rw [radial, paired_trace _ hη, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  rfl

theorem paired_bound (A : Sq) {w : ℂ} (hw : ‖w‖ = 1) (hη : 0 < η)
    (r : ℝ) (i : Fin n) : |paired A w η r i| ≤ 1 / η := by
  rw [paired, abs_neg]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, hw, one_mul]
  exact entry_bound _ hη _ _

theorem paired_lipschitz (A : Sq) {w : ℂ} (hw : ‖w‖ = 1) (hη : 0 < η)
    (r s : ℝ) (i : Fin n) :
    |paired A w η r i - paired A w η s i| ≤ |r-s| / η^2 := by
  unfold paired
  rw [neg_sub_neg, abs_sub_comm, ← Complex.sub_re, ← mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, hw, one_mul]
  apply (entry_lipschitz A _ _ hη _ _).trans
  rw [← sub_mul, norm_mul, hw, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

private theorem average_le {f : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |f i| ≤ c) : |(∑ i, f i) / n| ≤ c := by
  by_cases hn : n = 0
  · rw [show (n:ℝ) = 0 by simp [hn], div_zero, abs_zero]
    exact hc
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
    div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ
    (fun i => |f i|) c (fun i _ => h i)

theorem radial_bound (A : Sq) {w : ℂ} (hw : ‖w‖ = 1) (hη : 0 < η)
    (r : ℝ) : |radial A w η r| ≤ 1 / η := by
  rw [radial_average A w r hη]
  exact average_le (by positivity) (paired_bound A hw hη r)

theorem radial_lipschitz (A : Sq) {w : ℂ} (hw : ‖w‖ = 1) (hη : 0 < η)
    (r s : ℝ) : |radial A w η r - radial A w η s| ≤ |r-s| / η^2 := by
  rw [radial_average A w r hη, radial_average A w s hη, ← sub_div,
    ← Finset.sum_sub_distrib]
  exact average_le (by positivity) (paired_lipschitz A hw hη r s)

end
end SpectralEdge.BlockGreen
