module

public import Jacobi

/-!
# Finite Hermitized resolvent and the paired diagonal

The row copy of i is indexed by Sum.inl i and the column copy by
Sum.inr i. The regularized derivative involves the entries of the
lower-left block pairing these two copies.
-/

@[expose] public section

namespace SpectralEdge.BlockGreen
open Matrix Jacobi
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} {η : ℝ}
abbrev Doubled (n : ℕ) := Fin n ⊕ Fin n
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ
local notation "Big" => Matrix (Doubled n) (Doubled n) ℂ

def H (B : Sq) : Big := fromBlocks 0 B Bᴴ 0
def base (B : Sq) (η : ℝ) : Big := H B - ((η:ℂ)*Complex.I) • (1:Big)
def G (B : Sq) (η : ℝ) : Big := (base B η)⁻¹

theorem H_self (B : Sq) : (H B)ᴴ = H B := by
  simp [H, fromBlocks_conjTranspose]

theorem base_star (B : Sq) (η : ℝ) :
    (base B η)ᴴ = H B + ((η:ℂ)*Complex.I) • (1:Big) := by
  simp [base, H_self, conjTranspose_smul, Complex.star_def]

theorem square (B : Sq) (η : ℝ) :
    (base B η)ᴴ * base B η = H B * H B + (η:ℂ)^2 • (1:Big) := by
  rw [base_star, base, add_mul, mul_sub, mul_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have he : (η:ℂ)*Complex.I * ((η:ℂ)*Complex.I) = -((η:ℂ)^2) := by
    rw [← sq, mul_pow, Complex.I_sq, mul_neg_one]
  rw [he, neg_smul]
  abel

private theorem diag_scalar (x : ℂ) :
    x • (1:Big) = fromBlocks (x • (1:Sq)) 0 0 (x • (1:Sq)) := by
  rw [← fromBlocks_one (l := Fin n) (m := Fin n), fromBlocks_smul, smul_zero]

theorem square_blocks (B : Sq) (η : ℝ) :
    (base B η)ᴴ * base B η = fromBlocks (gram Bᴴ η) 0 0 (gram B η) := by
  rw [square, diag_scalar]
  simp [H, Jacobi.gram, fromBlocks_multiply, fromBlocks_add]

private theorem gram_unit (B : Sq) (hη : 0 < η) : IsUnit (gram B η).det := by
  rw [gram_det]
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (gramProd_pos B hη).ne')

private def D (B : Sq) (η : ℝ) : Big :=
  fromBlocks (gram Bᴴ η)⁻¹ 0 0 (gram B η)⁻¹

private theorem left (B : Sq) (hη : 0 < η) :
    (D B η * (base B η)ᴴ) * base B η = 1 := by
  rw [Matrix.mul_assoc, square_blocks, D, fromBlocks_multiply]
  simp [Matrix.nonsing_inv_mul _ (gram_unit B hη),
    Matrix.nonsing_inv_mul _ (gram_unit Bᴴ hη)]

theorem G_mul (B : Sq) (hη : 0 < η) : G B η * base B η = 1 := by
  rw [G, Matrix.inv_eq_left_inv (left B hη)]
  exact left B hη

theorem mul_G (B : Sq) (hη : 0 < η) : base B η * G B η = 1 :=
  (mul_eq_one_comm).mp (G_mul B hη)

/-- Explicit finite block inverse with the regularized Gram factors
on the left. -/
theorem blocks (B : Sq) (hη : 0 < η) :
    G B η = fromBlocks (((η:ℂ)*Complex.I) • (gram Bᴴ η)⁻¹)
      ((gram Bᴴ η)⁻¹ * B) ((gram B η)⁻¹ * Bᴴ)
      (((η:ℂ)*Complex.I) • (gram B η)⁻¹) := by
  rw [G, Matrix.inv_eq_left_inv (left B hη), base_star, diag_scalar]
  simp [D, H, fromBlocks_add, fromBlocks_multiply, Matrix.mul_smul]

theorem paired_trace (B : Sq) (hη : 0 < η) :
    resolventTrace B η = ∑ i, G B η (Sum.inr i) (Sum.inl i) := by
  rw [blocks B hη]
  rfl

def radial (A : Sq) (w : ℂ) (η r : ℝ) : ℝ :=
  -(w * resolventTrace (A - ((r:ℂ)*w) • (1:Sq)) η).re / n

theorem radial_hasDerivAt (A : Sq) (w : ℂ) (r : ℝ) (hη : 0 < η) :
    HasDerivAt (fun t : ℝ => potential (A - ((t:ℂ)*w) • (1 : Sq)) η)
      (radial A w η r) r :=
  radial_derivative A w r hη

theorem H_sub (B C : Sq) : H (B-C) = H B - H C := by
  simp [H, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem H_scalar_square (a : ℂ) :
    (H (a • (1:Sq)))ᴴ * H (a • (1:Sq)) = ((‖a‖^2 : ℝ) : ℂ) • (1:Big) := by
  rw [H_self, diag_scalar]
  simp only [H, fromBlocks_multiply, conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, Complex.mul_conj', Complex.conj_mul',
    Complex.ofReal_pow, smul_zero]

theorem resolvent_identity (A : Sq) (z u : ℂ) (hη : 0 < η) :
    G (A - z • 1) η - G (A - u • 1) η =
      G (A - z • 1) η * (H ((z-u) • (1:Sq)) * G (A - u • 1) η) := by
  have he : H ((z-u) • (1:Sq)) =
      base (A - u • 1) η - base (A - z • 1) η := by
    rw [base, base, sub_sub_sub_cancel_right, ← H_sub, sub_smul]
    rw [show A - u • (1:Sq) - (A - z • (1:Sq)) =
      z • (1:Sq) - u • (1:Sq) by abel]
  rw [he, Matrix.sub_mul, mul_G _ hη, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, G_mul _ hη, Matrix.one_mul]

end
end SpectralEdge.BlockGreen
