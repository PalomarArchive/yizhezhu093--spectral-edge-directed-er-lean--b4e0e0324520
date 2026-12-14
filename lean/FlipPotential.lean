module

public import Envelope

/-!
# Effect of one entry on the regularized potential

Along a single-entry perturbation the derivative is a single entry
of the lower-left Green block divided by n. No Hilbert–Schmidt factor
or spectral simplicity assumption is needed.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Envelope
open Matrix Jacobi BlockGreen ModelMoment Bernoulli
open scoped ComplexConjugate
variable {n : ℕ} {η : ℝ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

private theorem tr_term (M D : Sq) (η : ℝ) :
    ((gram M η)⁻¹ * (Dᴴ * M + Mᴴ * D)).trace.re / 2 =
      (((gram M η)⁻¹ * Mᴴ) * D).trace.re := by
  have hg : (gram M η)ᴴ = gram M η := by simp [Jacobi.gram, conjTranspose_smul]
  have he : ((gram M η)⁻¹ * (Dᴴ * M)).trace =
      conj ((((gram M η)⁻¹ * Mᴴ) * D).trace) := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      hg, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.trace_add, he, ← Matrix.mul_assoc, Complex.add_re, Complex.conj_re]
  ring

private theorem tr_one (M D : Sq) (x y : Fin n)
    (hs : ∀ i j, i ≠ x ∨ j ≠ y → D i j = 0) :
    (M * D).trace = M y x * D x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · intro i _ hi
      rw [hs _ _ (Or.inl hi),mul_zero]
    · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun i _ => by rw [hs _ _ (Or.inr hj),mul_zero]
  · simp

private theorem direction_one (M D : Sq) (x y : Fin n)
    (hs : ∀ i j, i ≠ x ∨ j ≠ y → D i j = 0) (he : 0 < η) :
    HasDerivAt (fun t : ℝ => potential (M + (t:ℂ) • D) η)
      ((G M η (.inr y) (.inl x) * D x y).re / n) 0 := by
  have h := directional M D he
  rw [tr_term,tr_one _ _ x y hs] at h
  rw [blocks M he]
  exact h

private theorem derivative_at (A D : Sq) (x y : Fin n)
    (hs : ∀ i j, i ≠ x ∨ j ≠ y → D i j = 0) (he : 0 < η) (r : ℝ) :
    HasDerivAt (fun t : ℝ => potential (A + (t:ℂ) • D) η)
      ((G (A + (r:ℂ) • D) η (.inr y) (.inl x) * D x y).re / n) r := by
  let M := A + (r:ℂ) • D
  let g (t : ℝ) := potential (M + (t:ℂ) • D) η
  let v := (G M η (.inr y) (.inl x) * D x y).re / n
  have hg : HasDerivAt g v (r-r) := by
    rw [sub_self]
    exact direction_one M D x y hs he
  have ht : HasDerivAt (fun t : ℝ => t-r) 1 r := (hasDerivAt_id' r).sub_const r
  have hf := hg.comp (h := fun t => t-r) r ht
  have eq : g ∘ (fun t : ℝ => t-r) = fun t : ℝ => potential (A + (t:ℂ) • D) η := by
    funext t
    simp only [Function.comp_apply,g,M,add_assoc, ← add_smul, Complex.ofReal_sub,
      add_sub_cancel]
  rw [eq,mul_one] at hf
  exact hf

theorem flip_bound (he : 0 < η) (z : ℂ) (e : Fin n × Fin n)
    (ω σ : Ω n) (h : ∀ j, j ≠ e → ω j = σ j) :
    |val η z ω - val η z σ| ≤ 1 / η / n := by
  let A := shifted z σ
  let D := shifted z ω - shifted z σ
  obtain ⟨x,y⟩ := e
  have heq : D = matrix ω - matrix σ := sub_sub_sub_cancel_right _ _ _
  have hs (i j) (hj : i ≠ x ∨ j ≠ y) : D i j = 0 := by
    have ht : (i,j) ≠ (x,y) := fun e => hj.elim (fun ha => ha (Prod.mk.inj e).1)
      (fun hb => hb (Prod.mk.inj e).2)
    simp [heq, matrix, h _ ht]
  have hb : ‖D x y‖ ≤ 1 := by rw [heq, Matrix.sub_apply, matrix, matrix]; split_ifs <;> simp
  let f (t : ℝ) := potential (A + (t:ℂ) • D) η
  let g (t : ℝ) := (G (A + (t:ℂ) • D) η (.inr y) (.inl x) * D x y).re / n
  have hg (t) : HasDerivAt f (g t) t := derivative_at A D x y hs he t
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have h₀ : f 0 = val η z σ := by simp [f,A,val_eq]
  have h₁ : f 1 = val η z ω := by simp [f,A,D,val_eq]
  rw [h₀,h₁,sub_zero,div_one] at ht
  rw [← ht,show g t = _ from rfl, abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (entry_bound _ he _ _)

end SpectralEdge.Envelope
end
