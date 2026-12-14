module

public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace SpectralEdge.Resolvent

open Complex Matrix
open scoped ComplexConjugate

noncomputable section

/-!
Section 3 and the algebra in Section 6.4.  The branch space and the
domain of the branch operator may be different vector spaces.  These
lemmas concern elimination on the domain; they do not claim that a
specific infinite tree operator is closed or has a bounded inverse.
-/

/-- Eliminate the second variable from the two block equations.
W only needs to be a left inverse on the domain D of the branch block. -/
theorem schur_eliminate {R B D : Type*}
    [AddCommGroup R] [Module ℂ R] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D] (J : R → R)
    (K : D →ₗ[ℂ] R) (T : R → B) (L : D → B) (W : B →ₗ[ℂ] D)
    (hW : Function.LeftInverse W L)
    {x f : R} {y : D} (h₁ : J x + K y = f) (h₂ : T x + L y = 0) :
    J x - K (W (T x)) = f := by
  have h := congrArg W h₂
  rw [map_add, hW y, map_zero] at h
  have hy : y = -W (T x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  rw [hy, map_neg, ← sub_eq_add_neg] at h₁
  exact h₁

abbrev RootMatrix := Matrix (Fin 2) (Fin 2) ℂ

def block (U V : ℝ) (z : ℂ) : RootMatrix :=
  !![-I * U, -z; -conj z, -I * V]

def correction (η U V : ℝ) : RootMatrix :=
  !![I * ((U : ℂ) - η), 0; 0, I * ((V : ℂ) - η)]

def numerator (U V : ℝ) (z : ℂ) : RootMatrix :=
  !![I * V, -z; -conj z, I * U]

def den (U V : ℝ) (z : ℂ) : ℂ := z * conj z + U * V

def green (U V : ℝ) (z : ℂ) : RootMatrix :=
  (den U V z)⁻¹ • numerator U V z

variable {η U V : ℝ} {z : ℂ}

lemma den_real (U V : ℝ) (z : ℂ) :
    den U V z = ((‖z‖^2 + U * V : ℝ) : ℂ) := by
  rw [den, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_add, ofReal_mul]

lemma den_ne_zero (hU : 0 < U) (hV : 0 < V) (z : ℂ) : den U V z ≠ 0 := by
  rw [den_real, ofReal_ne_zero]
  exact (show 0 < ‖z‖^2 + U * V by positivity).ne'

lemma block_correction (η U V : ℝ) (z : ℂ) :
    block η η z - correction η U V = block U V z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, correction] <;> ring

lemma numerator_mul (U V : ℝ) (z : ℂ) :
    numerator U V z * block U V z = den U V z • (1 : RootMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator, block, den, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

lemma green_mul (hU : 0 < U) (hV : 0 < V) (z : ℂ) :
    green U V z * block U V z = 1 := by
  rw [green, smul_mul_assoc, numerator_mul, inv_smul_smul₀ (den_ne_zero hU hV z)]

/-- The displayed two-by-two inversion from Section 3. -/
theorem root_inverse (hU : 0 < U) (hV : 0 < V) (z : ℂ) :
    (block U V z)⁻¹ = green U V z :=
  Matrix.inv_eq_left_inv (green_mul hU hV z)

/-- Schur-complement formula given the diagonal branch correction.
It applies to every forcing vector f on the two root coordinates. -/
theorem root_solution {B D : Type*} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D] (K : D →ₗ[ℂ] (Fin 2 → ℂ))
    (T : (Fin 2 → ℂ) → B) (L : D → B) (W : B →ₗ[ℂ] D)
    (hW : Function.LeftInverse W L) (hU : 0 < U) (hV : 0 < V)
    (hc : ∀ x, K (W (T x)) = (correction η U V).mulVec x)
    {x f : Fin 2 → ℂ} {y : D}
    (h₁ : (block η η z).mulVec x + K y = f) (h₂ : T x + L y = 0) :
    x = (green U V z).mulVec f := by
  have h := schur_eliminate (block η η z).mulVec K T L W hW h₁ h₂
  rw [hc, ← Matrix.sub_mulVec, block_correction] at h
  rw [← h, Matrix.mulVec_mulVec, green_mul hU hV, Matrix.one_mulVec]

/-- The top left diagonal message in the paper's normalization. -/
theorem root_message (hU : 0 < U) (hV : 0 < V) (z : ℂ) :
    -I * (block U V z)⁻¹ 0 0 = ((V / (‖z‖ ^ 2 + U * V) : ℝ) : ℂ) := by
  rw [root_inverse hU hV, green, den_real, Matrix.smul_apply, smul_eq_mul, ofReal_div]
  simp only [numerator, Matrix.cons_val_zero]
  rw [div_eq_mul_inv]
  generalize ((‖z‖^2 + U * V : ℝ) : ℂ)⁻¹ = D
  change -I * (D * (I * V)) = V * D
  calc
    _ = -(I * I) * ((V : ℂ) * D) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

theorem message_bounds (hη : 0 < η) (hU : η ≤ U) (hV : 0 < V) (z : ℂ) :
    0 < V / (‖z‖ ^ 2 + U * V) ∧ V / (‖z‖ ^ 2 + U * V) ≤ η⁻¹ := by
  have hu := hη.trans_le hU
  have hpos : 0 < ‖z‖^2 + U * V := by positivity
  refine ⟨div_pos hV hpos, ?_⟩
  rw [← one_div, div_le_div_iff₀ hpos hη]
  nlinarith [mul_le_mul_of_nonneg_right hU hV.le, sq_nonneg ‖z‖]

/-- After all branch blocks have been inverted, their entries at the
coupled vertices vanish off the diagonal. For disjoint incoming and
outgoing neighbor sets the two mixed sums therefore vanish. -/
lemma branch_sum {ι : Type*} (A B : Finset ι) (G : ι → ι → ℂ)
    (hoff : ∀ i j, i ≠ j → G i j = 0) (hd : Disjoint A B) :
    (∑ i ∈ A, ∑ j ∈ B, G i j) = 0 := by
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => hoff i j ?_
  exact fun h => (Finset.disjoint_left.mp hd hi) (h.symm ▸ hj)

lemma branch_diag {ι : Type*} (A : Finset ι) (G : ι → ι → ℂ) (X : ι → ℝ)
    (hoff : ∀ i j, i ≠ j → G i j = 0) (hdiag : ∀ i, G i i = I * X i) :
    (∑ i ∈ A, ∑ j ∈ A, G i j) = I * ((∑ i ∈ A, X i : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => hoff i j hji.symm), hdiag]

theorem branch_correction {ι : Type*} (A B : Finset ι) (G : ι → ι → ℂ) (X : ι → ℝ)
    (hoff : ∀ i j, i ≠ j → G i j = 0) (hdiag : ∀ i, G i i = I * X i)
    (hd : Disjoint A B) (η : ℝ) :
    !![∑ i ∈ A, ∑ j ∈ A, G i j, ∑ i ∈ A, ∑ j ∈ B, G i j;
       ∑ i ∈ B, ∑ j ∈ A, G i j, ∑ i ∈ B, ∑ j ∈ B, G i j] =
    correction η (η + ∑ i ∈ A, X i) (η + ∑ i ∈ B, X i) := by
  rw [branch_diag A G X hoff hdiag, branch_diag B G X hoff hdiag, branch_sum A B G hoff hd,
    branch_sum B A G hoff hd.symm]
  simp [correction]

/-! Section 6.4: restoring one real edge and checking both endpoint budgets. -/

variable {x y a : ℝ}

def edgeBlock (x y a : ℝ) : RootMatrix :=
  !![-I / x, a; a, -I / y]

def edgeNumerator (x y a : ℝ) : RootMatrix :=
  !![I * x, (a : ℂ) * x * y; (a : ℂ) * x * y, I * y]

def scale (x y a : ℝ) := 1 + a^2 * x * y

lemma scale_pos (hx : 0 < x) (hy : 0 < y) (a : ℝ) : 0 < scale x y a := by
  unfold scale; positivity

lemma edge_product (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    edgeNumerator x y a * edgeBlock x y a = (scale x y a : ℂ) • (1 : RootMatrix) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [edgeNumerator, edgeBlock, scale, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem restored_inverse (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    (edgeBlock x y a)⁻¹ = (scale x y a : ℂ)⁻¹ • edgeNumerator x y a := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, edge_product hx hy, inv_smul_smul₀
    (ofReal_ne_zero.mpr (scale_pos hx hy a).ne')]

theorem restored_messages (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    -I * (edgeBlock x y a)⁻¹ 0 0 = ((x / scale x y a : ℝ) : ℂ) ∧
    -I * (edgeBlock x y a)⁻¹ 1 1 = ((y / scale x y a : ℝ) : ℂ) := by
  have hi (u v : ℂ) : -I * (v⁻¹ * (I * u)) = u / v := by
    calc
      _ = -(I * I) * (u * v⁻¹) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul, div_eq_mul_inv]
  rw [restored_inverse hx hy]
  simp only [Matrix.smul_apply, smul_eq_mul, edgeNumerator, ofReal_div,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hi _ _, hi _ _⟩

def weight (x y a : ℝ) := a^2 * x * y / scale x y a

theorem endpoints (x y a : ℝ) :
    a^2 * (x / scale x y a) * y = weight x y a ∧
    a^2 * x * (y / scale x y a) = weight x y a := by
  unfold weight
  constructor <;> ring

theorem occupancy (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    0 ≤ weight x y a ∧ weight x y a < 1 ∧
    weight x y a * (1 - weight x y a) =
      a^2 * (x / scale x y a) * (y / scale x y a) := by
  have hp := scale_pos hx hy a
  unfold weight
  refine ⟨div_nonneg (by positivity) hp.le, (div_lt_one hp).mpr ?_, ?_⟩
  · unfold scale; linarith
  · field_simp
    unfold scale
    ring

theorem ordinary_weight (x y : ℝ) : weight x y 1 = x * y / (1 + x * y) := by
  simp [weight, scale]

theorem pair_weight (hU : 0 < U) (hV : 0 < V) (r : ℝ) :
    weight (1 / U) (1 / V) (-r) = r^2 / (r^2 + U * V) := by
  have hU' := div_pos one_pos hU
  have hV' := div_pos one_pos hV
  have hp := scale_pos hU' hV' (-r)
  have hq : 0 < r^2 + U * V := by positivity
  unfold weight
  rw [div_eq_div_iff hp.ne' hq.ne']
  unfold scale
  field_simp
  ring

/-- The scalar Schur equation at one endpoint gives an exact unit
budget. The finite incident set can be empty. -/
theorem feasibility {ι : Type*} (A : Finset ι) (coeff msg : ι → ℝ)
    (hη : 0 < η) (hy : ∀ i ∈ A, 0 ≤ msg i)
    (hX : x = (η + ∑ i ∈ A, coeff i ^ 2 * msg i)⁻¹) :
    0 < x ∧ 0 < η * x ∧ (∀ i ∈ A, 0 ≤ coeff i ^ 2 * x * msg i) ∧
    η * x + ∑ i ∈ A, coeff i ^ 2 * x * msg i = 1 := by
  have hpos : 0 < η + ∑ i ∈ A, coeff i ^ 2 * msg i :=
    add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg fun i hi =>
      mul_nonneg (sq_nonneg _) (hy i hi))
  have hx : 0 < x := hX.symm ▸ inv_pos.mpr hpos
  refine ⟨hx, mul_pos hη hx, fun i hi =>
    mul_nonneg (mul_nonneg (sq_nonneg _) hx.le) (hy i hi), ?_⟩
  calc
    _ = (η + ∑ i ∈ A, coeff i ^ 2 * msg i) * x := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := by rw [hX, mul_inv_cancel₀ hpos.ne']

end

end SpectralEdge.Resolvent
