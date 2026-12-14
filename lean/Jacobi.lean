module

public import MatrixPotential
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Finite matrix logarithmic differentiation

Prove Jacobi's formula by differentiating the finite Leibniz expansion,
regrouping by the entry's column and using the adjugate expression for
Cramer's rule. This avoids imposing any simple-spectrum condition.
-/

@[expose] public section

namespace SpectralEdge.Jacobi
open Matrix Hermitization
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} {r η : ℝ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

private theorem update_prod (A B : Sq) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∏ j, (A.updateCol i (fun k => B k i)) (σ j) j) =
      (∏ j ∈ Finset.univ.erase i, A (σ j) j) * B (σ i) i := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Matrix.updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => Matrix.updateCol_ne (Finset.mem_erase.mp hj).1

private theorem trace_adjugate (A B : Sq) :
    (A.adjugate * B).trace =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * B (σ i) i := by
  have he (i : Fin n) : (A.adjugate * B) i i =
      (A.updateCol i (fun k => B k i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [Matrix.trace, diag_apply, he, Matrix.det_apply', update_prod, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem det_derivative {A : ℝ → Sq} {B : Sq}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) r) :
    HasDerivAt (fun t => (A t).det) (((A r).adjugate * B).trace) r := by
  rw [trace_adjugate]
  simp_rw [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul, mul_comm] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => A t (σ i) i) (f' := fun i => B (σ i) i)
      (fun i _ => h (σ i) i))

theorem log_det_derivative {A : ℝ → Sq} {B : Sq} {p : ℝ} (hp : 0 < p)
    (he : (A r).det = p)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) r) :
    HasDerivAt (fun t => Real.log (A t).det.re) (((A r)⁻¹ * B).trace.re) r := by
  have hd : HasDerivAt (fun t => (A t).det.re) (((A r).adjugate * B).trace.re) r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (det_derivative h)
  have hn : (A r).det.re = p := by rw [he, Complex.ofReal_re]
  have hl := hd.log (hn.symm ▸ hp.ne')
  rw [hn] at hl
  rw [Matrix.inv_def, Ring.inverse_eq_inv, he, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
  exact hl

def gram (M : Sq) (η : ℝ) := Mᴴ * M + ((η:ℂ)^2) • (1 : Sq)

def gramProd (M : Sq) (η : ℝ) := ∏ i, (singular M i ^ 2 + η^2)

theorem gramProd_pos (M : Sq) (hη : 0 < η) : 0 < gramProd M η :=
  Finset.prod_pos fun _ _ => by positivity

theorem gram_det (M : Sq) (η : ℝ) : (gram M η).det = gramProd M η := by
  have he := shift_det (Mᴴ * M) (-((η:ℂ)^2))
  rw [neg_smul, sub_eq_add_neg, ← neg_add, Matrix.det_neg] at he
  have he' (i : Fin n) : -((η:ℂ)^2) - Eigenlists.spectrum (Mᴴ * M) i =
      -((singular M i ^ 2 + η^2 : ℝ) : ℂ) := by
    obtain ⟨t, ht, ht'⟩ := gram_root M i
    rw [singular, ht', Complex.ofReal_re, Real.sq_sqrt ht]
    push_cast
    ring
  simp_rw [he'] at he
  rw [Finset.prod_neg, Finset.card_univ, ← Complex.ofReal_prod] at he
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Fin n)) (neg_ne_zero.mpr
    (one_ne_zero : (1:ℂ) ≠ 0)))
  simpa only [gram, gramProd, add_comm] using he

/-- Mean of the regularized logarithms of all singular values. -/
def potential (M : Sq) (η : ℝ) : ℝ :=
  (∑ i, Regularized.value η (singular M i)) / n

theorem potential_eq (M : Sq) (hη : 0 < η) :
    potential M η = Real.log (gram M η).det.re / 2 / n := by
  rw [gram_det, Complex.ofReal_re, gramProd, Real.log_prod
    (fun i _ => by positivity), Finset.sum_div]
  rfl

private theorem entry_deriv (M D : Sq) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (M + (t:ℂ) • D) i j) (D i j) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt (x := 0)
  have h1 : HasDerivAt (fun t : ℝ => M i j + (t : ℂ) * D i j) (1 * D i j) 0 :=
    (h.mul_const (D i j)).const_add (M i j)
  simpa only [one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h1

theorem gram_entry_deriv (M D : Sq) (η : ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => gram (M + (t:ℂ) • D) η i j) ((Dᴴ * M + Mᴴ * D) i j) 0 := by
  have h (k : Fin n) :
      HasDerivAt (fun t : ℝ => (M + (t:ℂ) • D)ᴴ i k * (M + (t:ℂ) • D) k j)
        (Dᴴ i k * M k j + Mᴴ i k * D k j) 0 := by
    simp_rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    have hm := (entry_deriv Mᴴ Dᴴ i k).fun_mul (entry_deriv M D k j)
    simpa only [Matrix.add_apply, Matrix.smul_apply, Complex.ofReal_zero,
      zero_smul, Matrix.zero_apply, add_zero] using hm
  simp only [gram, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.add_const
  exact HasDerivAt.fun_sum fun k _ => h k

/-- Fréchet-direction test along any real matrix line. -/
theorem directional (M D : Sq) (hη : 0 < η) :
    HasDerivAt (fun t : ℝ => potential (M + (t:ℂ) • D) η)
      (((gram M η)⁻¹ * (Dᴴ * M + Mᴴ * D)).trace.re / 2 / n) 0 := by
  have he : (gram (M + ((0:ℝ):ℂ) • D) η).det = (gramProd M η : ℂ) := by
    simpa using gram_det M η
  have h := log_det_derivative (A := fun t : ℝ => gram (M + (t:ℂ) • D) η)
    (B := Dᴴ * M + Mᴴ * D) (gramProd_pos M hη) he (gram_entry_deriv M D η)
  simp_rw [fun N : Sq => potential_eq N hη]
  simpa using (h.div_const 2).div_const (n:ℝ)

/-- Lower-left resolvent block trace, without the factor 1/n. -/
def resolventTrace (M : Sq) (η : ℝ) : ℂ := ((gram M η)⁻¹ * Mᴴ).trace

private theorem gram_hermitian (M : Sq) (η : ℝ) : (gram M η)ᴴ = gram M η := by
  simp [gram, conjTranspose_smul]

private theorem trace_conjugate (M : Sq) (η : ℝ) :
    ((gram M η)⁻¹ * M).trace = conj (resolventTrace M η) := by
  rw [resolventTrace, ← Complex.star_def, ← Matrix.trace_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    gram_hermitian, Matrix.trace_mul_comm]

private theorem trace_factor (M : Sq) (w : ℂ) (η : ℝ) :
    ((gram M η)⁻¹ * (((-w) • (1 : Sq))ᴴ * M + Mᴴ * ((-w) • (1 : Sq)))).trace.re / 2 =
      -(w * resolventTrace M η).re := by
  rw [conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_conjugate, Complex.star_def]
  unfold resolventTrace
  simp only [map_neg, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Finite matrix shift derivative. For B=A−zI the right side is
−Re(w tr((B*B+η²I)⁻¹B*))/n. It applies to every shift and direction,
also when the shifted matrix is singular. -/
theorem shift_derivative (A : Sq) (z w : ℂ) (hη : 0 < η) :
    HasDerivAt (fun t : ℝ => potential (A - (z+(t:ℂ)*w) • (1 : Sq)) η)
      (-(w * resolventTrace (A - z • (1 : Sq)) η).re / n) 0 := by
  have he (t : ℝ) : A - (z+(t:ℂ)*w) • (1 : Sq) =
      A - z • (1 : Sq) + (t:ℂ) • ((-w) • (1 : Sq)) := by
    rw [add_smul, sub_add_eq_sub_sub, smul_smul, mul_neg, neg_smul, sub_eq_add_neg]
  simp_rw [he]
  rw [← trace_factor]
  exact directional _ _ hη

theorem radial_derivative (A : Sq) (w : ℂ) (r : ℝ) (hη : 0 < η) :
    HasDerivAt (fun t : ℝ => potential (A - ((t:ℂ)*w) • (1 : Sq)) η)
      (-(w * resolventTrace (A - ((r:ℂ)*w) • (1 : Sq)) η).re / n) r := by
  have hs := shift_derivative A ((r:ℂ)*w) w hη
  have ht : HasDerivAt (fun t : ℝ => t-r) 1 r := (hasDerivAt_id' r).sub_const r
  have h := (show HasDerivAt
    (fun t : ℝ => potential (A - ((r:ℂ)*w + (t:ℂ)*w) • (1:Sq)) η)
    (-(w * resolventTrace (A - ((r:ℂ)*w) • (1:Sq)) η).re / n) (r-r) from
      (sub_self r).symm ▸ hs).comp (h := fun t => t-r) r ht
  simpa only [Function.comp_def, Complex.ofReal_sub, sub_mul, add_sub_cancel, mul_one] using h

end
end SpectralEdge.Jacobi
