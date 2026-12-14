module

public import BernDegree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
## The reciprocal characteristic polynomial

Expand each column of I − z A into one centered column, a constant
column and a basis vector. Two constant columns give zero determinant.
-/

@[expose] public section

namespace SpectralEdge.RandomCharpoly
open MeasureTheory Bernoulli Equiv Finset Polynomial
noncomputable section

variable {n : ℕ}

/-- One real coefficient, with the alternating sign removed. -/
def coeffTerm (d : ℝ) (S T : Finset (Fin n)) (ω : Ω n) : ℂ[X] :=
  (-X)^(S.card + T.card) * C (((prob d n)^T.card * minor d S (S ∪ T) ω : ℝ) : ℂ)

private theorem id_prod (S T : Finset (Fin n)) (σ : Perm (Fin n)) :
    (∏ i ∈ (univ \ S) \ T, (1 : Matrix (Fin n) (Fin n) ℂ[X]) (σ i) i) =
      if σ.support ⊆ S ∪ T then 1 else 0 := by
  split
  · next he =>
    apply Finset.prod_eq_one
    intro i hi
    obtain ⟨hi',ht⟩ := mem_sdiff.mp hi
    have hd : σ i = i := Perm.notMem_support.mp (fun hp =>
      (mem_union.mp (he hp)).elim (mem_sdiff.mp hi').2 ht)
    change (1 : Matrix (Fin n) (Fin n) ℂ[X]) (σ i) i = 1
    rw [Matrix.one_apply, if_pos hd]
  · next he =>
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp he
    have h : i ∈ (univ \ S) \ T := by simpa [or_comm] using hn
    exact prod_eq_zero h (by simp [Perm.mem_support.mp hi])

private theorem one_term (d : ℝ) (S T : Finset (Fin n)) (ω : Ω n) :
    (∑ σ : Perm (Fin n), (((Perm.sign σ : ℤ) : ℂ[X]) *
      ((∏ i ∈ S, -X * C ((center (prob d n) (ω (σ i,i)) : ℝ) : ℂ)) *
      ((∏ _i ∈ T, -X * C (prob d n : ℂ)) *
      ∏ i ∈ (univ \ S) \ T, (1 : Matrix (Fin n) (Fin n) ℂ[X]) (σ i) i)))) =
        coeffTerm d S T ω := by
  unfold coeffTerm minor supportedPerms
  rw [sum_filter, Finset.mul_sum, Complex.ofReal_sum, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [id_prod]
  by_cases h : σ.support ⊆ S ∪ T
  · rw [if_pos h, if_pos h, prod_mul_distrib, prod_const, prod_const, mul_pow, pow_add]
    unfold walsh edges
    rw [prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_intCast, map_mul, map_prod, map_pow, map_intCast]
    ring
  · simp [h]

private theorem rev_expand (d : ℝ) (ω : Ω n) :
    (matrix ω).charpolyRev = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      ∑ T ∈ (univ \ S).powerset, coeffTerm d S T ω := by
  let f (σ : Perm (Fin n)) (i : Fin n) := -X * C ((center (prob d n) (ω (σ i,i)) : ℝ) : ℂ)
  let g (_i : Fin n) := -X * C (prob d n : ℂ)
  let h (σ : Perm (Fin n)) (i : Fin n) := (1 : Matrix (Fin n) (Fin n) ℂ[X]) (σ i) i
  have he (σ : Perm (Fin n)) (i : Fin n) :
      (1 - (X : ℂ[X]) • (matrix ω).map C : Matrix (Fin n) (Fin n) ℂ[X]) (σ i) i =
      f σ i + (g i + h σ i) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      f, g, h, matrix, center]
    cases hb : ω (σ i,i) <;> simp
    ring
  rw [Matrix.charpolyRev, Matrix.det_apply']
  simp_rw [he, Finset.prod_add (f _) (fun i => g i + h _ i),
    Finset.prod_add g (h _), Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ => one_term d S T ω

private theorem on_support (d : ℝ) (S : Finset (Fin n)) (ω : Ω n) :
    (∑ T ∈ (univ \ S).powerset, coeffTerm d S T ω) =
      (-X)^S.card * C (minor d S S ω : ℂ) +
      (-X)^(S.card+1) * C (((prob d n) *
        (∑ j ∈ univ \ S, minor d S (insert j S) ω) : ℝ) : ℂ) := by
  let U := univ \ S
  have he : (∑ T ∈ U.powerset, coeffTerm d S T ω) =
      ∑ T ∈ insert ∅ (U.image fun j => ({j} : Finset (Fin n))), coeffTerm d S T ω := by
    symm
    apply sum_subset
    · intro T hT
      rcases mem_insert.mp hT with h | h
      · simp [h]
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        simpa using hj
    · intro T hT hsmall
      have ht : 1 < T.card := by
        rcases lt_trichotomy T.card 1 with h | h | h
        · have he := card_eq_zero.mp (show T.card = 0 by omega)
          simp [he] at hsmall
        · obtain ⟨j,rfl⟩ := card_eq_one.mp h
          exact False.elim (hsmall (mem_insert_of_mem
            (mem_image_of_mem _ (singleton_subset_iff.mp (mem_powerset.mp hT)))))
        · exact h
      have hs : (S ∪ T) \ S = T := by
        ext j
        have hn (hj : j ∈ T) : j ∉ S := (mem_sdiff.mp ((mem_powerset.mp hT) hj)).2
        simp only [mem_sdiff,mem_union]
        tauto
      have hz := minor_zero d (subset_union_left (s₁ := S) (s₂ := T)) (by rw [hs]; exact ht) ω
      simp [coeffTerm, hz]
  rw [he, sum_insert (by simp), sum_image]
  · simp only [coeffTerm, card_empty, add_zero, pow_zero, one_mul, union_empty,
      card_singleton, pow_one, show ∀ j, S ∪ {j} = insert j S from fun j => by
        ext i; simp [or_comm], Complex.ofReal_mul, Complex.ofReal_sum,
      map_mul, map_sum, mul_sum, U]
  · exact fun i _ j _ h => singleton_injective h

private theorem coeff_neg_X (m k : ℕ) (z : ℂ) :
    ((-X)^m * C z).coeff k = if m = k then (-1)^k * z else 0 := by
  rw [show (-X)^m * C z = C ((-1)^m * z) * X^m by
    rw [show (-X:ℂ[X]) = (-1)*X by ring, mul_pow, map_mul, map_pow, map_neg, map_one]
    ring, coeff_C_mul_X_pow]
  by_cases h : m = k
  · simp [h]
  · simp [h,Ne.symm h]

/-- Exact decomposition into centered minors of degrees k+1 and k. -/
theorem coefficient (d : ℝ) (ω : Ω n) (k : ℕ) :
    (matrix ω).charpolyRev.coeff (k+1) = (-1:ℂ)^(k+1) *
      ((core d (k+1) ω + prob d n * shift d k ω : ℝ) : ℂ) := by
  rw [rev_expand d]
  simp_rw [on_support]
  rw [finsetSum_coeff]
  simp only [coeff_add, coeff_neg_X, Nat.succ_inj, Finset.sum_add_distrib, core, shift,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_add, mul_sum,
    powersetCard_eq_filter, sum_filter,Complex.ofReal_zero, apply_ite Complex.ofReal, mul_ite,
    mul_zero]

/-- A dimension-free L² estimate on every coefficient of the actual
reverse characteristic polynomial, including the leading constant. -/
theorem coefficient_sq {d : ℝ} (hd : 0 ≤ d) (n k : ℕ) :
    (∫ ω, ‖(matrix ω).charpolyRev.coeff k‖^2 ∂law d n) ≤
      (1 + (k:ℝ)*d) * d^k := by
  cases k with
  | zero =>
    simp [coeff_zero_eq_eval_zero]
  | succ k =>
    have he (ω : Ω n) : ‖(matrix ω).charpolyRev.coeff (k+1)‖^2 =
        (core d (k+1) ω)^2 +
        2 * (core d (k+1) ω * (prob d n * shift d k ω)) +
        (prob d n * shift d k ω)^2 := by
      rw [coefficient d, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [he]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, core_shift_ortho, mul_zero, add_zero]
    refine le_trans (add_le_add (core_sq hd n (k+1)) (shift_sq hd n k)) ?_
    rw [show k+2 = k+1+1 by rfl, pow_succ d (k+1),Nat.cast_succ]
    exact le_of_eq (by ring)

end
end SpectralEdge.RandomCharpoly
