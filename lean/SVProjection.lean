module

public import SVMinmax

/-! ## Projecting a row onto the trailing singular space

In the ordered right singular basis the projection just masks out the
first ℓ coordinates. We compress all remaining coordinates into one
direction, the normalized projection of the new row. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix

variable {m n ℓ : ℕ}

def trailing (m ℓ : ℕ) := Finset.univ.filter (fun i : Fin m => ¬i.val < ℓ)

theorem split_sum {α : Type*} [AddCommMonoid α] (h : ℓ ≤ m) (f : Fin m → α) :
    (∑ i, f i) = (∑ i : Fin ℓ, f (Fin.castLE h i)) + ∑ i ∈ trailing m ℓ, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < ℓ) f]
  congr 1
  symm
  apply Finset.sum_bij (fun i _ => Fin.castLE h i)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i _ j _ he
    exact Fin.ext (congrArg (@Fin.val m) he)
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

def mass (ℓ : ℕ) (Y : Vec m) := ∑ i ∈ trailing m ℓ, Complex.normSq (Y i)

theorem mass_nonneg (ℓ : ℕ) (Y : Vec m) : 0 ≤ mass ℓ Y :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

def mask (m ℓ : ℕ) : Mat m m := diagonal (fun i => if i.val < ℓ then 0 else 1)

def projection (M : Mat n m) (ℓ : ℕ) : Mat m m := basis M * mask m ℓ * (basis M)ᴴ

theorem projection_hermitian (M : Mat n m) (ℓ : ℕ) : (projection M ℓ)ᴴ = projection M ℓ := by
  have hm : (mask m ℓ)ᴴ = mask m ℓ := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [mask]
    · simp [mask, diagonal_apply, h, Ne.symm h]
  rw [projection, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    hm, Matrix.mul_assoc]

theorem projection_sq (M : Mat n m) (ℓ : ℕ) :
    projection M ℓ * projection M ℓ = projection M ℓ := by
  have hm : mask m ℓ * mask m ℓ = mask m ℓ := by
    rw [mask, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split <;> simp
  unfold projection
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (basis M)ᴴ (basis M),
    basis_left, Matrix.mul_one, Matrix.mul_assoc _ (mask m ℓ) (mask m ℓ), hm]

theorem projection_coords (M : Mat n m) (ℓ : ℕ) (x : Vec m) (i : Fin m) :
    ((basis M)ᴴ *ᵥ (projection M ℓ *ᵥ x)) i =
      if i.val < ℓ then 0 else ((basis M)ᴴ *ᵥ x) i := by
  rw [projection, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    basis_left, Matrix.one_mul, ← mulVec_mulVec, mask, mulVec_diagonal]
  split <;> simp

theorem projection_energy (M : Mat n m) (ℓ : ℕ) (X : Vec m) :
    energy (projection M ℓ *ᵥ star X) = mass ℓ (X ᵥ* basis M) := by
  rw [← energy_coords M, energy, mass, trailing, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [projection_coords, ← star_vecMul]
  split <;> simp_all [Complex.star_def]

theorem row_energy (M : Mat n m) (X : Vec m) : energy (X ᵥ* basis M) = energy X := by
  rw [← energy_star, star_vecMul, energy_coords, energy_star]

/-- The first coordinate of the compressed vector is sent to the
trailing right singular subspace, the others to its orthogonal complement. -/
def inject (ℓ : ℕ) (Y : Vec m) : Vec (ℓ+1) →ₗ[ℂ] Vec m where
  toFun x i := if h : i.val < ℓ then x (Fin.succ ⟨i.val,h⟩)
    else star (Y i) * x 0 / (Real.sqrt (mass ℓ Y) : ℂ)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp [mul_add, add_div]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · rfl
    · ring

theorem inject_front (h : ℓ ≤ m) (Y : Vec m) (x : Vec (ℓ+1)) (i : Fin ℓ) :
    inject ℓ Y x (Fin.castLE h i) = x i.succ := by simp [inject]; rfl

theorem inject_tail (Y : Vec m) (x : Vec (ℓ+1)) (i : Fin m) (hi : i ∈ trailing m ℓ) :
    inject ℓ Y x i = star (Y i) * x 0 / (Real.sqrt (mass ℓ Y) : ℂ) := by
  simp [inject, (Finset.mem_filter.mp hi).2]

theorem inject_energy (h : ℓ ≤ m) (Y : Vec m) (hp : 0 < mass ℓ Y) (x : Vec (ℓ+1)) :
    energy (inject ℓ Y x) = energy x := by
  rw [energy,split_sum h, energy, Fin.sum_univ_succ, add_comm]
  simp_rw [inject_front]
  congr 1
  have he (i : Fin m) (hi : i ∈ trailing m ℓ) :
      Complex.normSq (inject ℓ Y x i) =
        Complex.normSq (Y i) * Complex.normSq (x 0) / mass ℓ Y := by
    rw [inject_tail Y x i hi, map_div₀, map_mul, Complex.star_def,
      Complex.normSq_conj, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hp.le]
  rw [Finset.sum_congr rfl he, ← Finset.sum_div, ← Finset.sum_mul]
  change mass ℓ Y * _ / mass ℓ Y = _
  field_simp

def compressed (h : ℓ ≤ m) (Y : Vec m) : Vec (ℓ+1) :=
  Fin.cons (α := fun _ => ℂ) (Real.sqrt (mass ℓ Y) : ℂ) (fun i => Y (Fin.castLE h i))

theorem compressed_energy (h : ℓ ≤ m) (Y : Vec m) :
    energy (compressed h Y) = energy Y := by
  rw [energy, Fin.sum_univ_succ, energy, split_sum h]
  simp only [compressed, Fin.cons_succ, Fin.cons_zero, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (mass_nonneg _ _)]
  rw [add_comm]
  rfl

theorem inject_dot (h : ℓ ≤ m) (Y : Vec m) (hp : 0 < mass ℓ Y) (x : Vec (ℓ+1)) :
    Y ⬝ᵥ inject ℓ Y x = compressed h Y ⬝ᵥ x := by
  rw [dotProduct, split_sum h, dotProduct, Fin.sum_univ_succ, add_comm]
  simp only [inject_front,compressed, Fin.cons_succ, Fin.cons_zero]
  congr 1
  have he (i : Fin m) (hi : i ∈ trailing m ℓ) :
      Y i * inject ℓ Y x i =
        (Complex.normSq (Y i) : ℂ) * x 0 / (Real.sqrt (mass ℓ Y) : ℂ) := by
    rw [inject_tail Y x i hi, Complex.star_def, ← mul_div_assoc, ← mul_assoc, Complex.mul_conj]
  rw [Finset.sum_congr rfl he, ← Finset.sum_div, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hs : (Real.sqrt (mass ℓ Y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [div_eq_iff hs, mul_right_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hp.le]
  rfl

end SpectralEdge.SingularUpdate
end
