module

public import Hermitization
public import ModelEdge
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The reverse characteristic polynomial and all power traces

We use scalar polynomial factorization to compute det(p(A)).  This does
not require a basis of eigenvectors, and works for repeated eigenvalues.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.EigenChar
open Matrix Polynomial Eigenlists Bernoulli Finset
variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

theorem polynomial_det (A : Sq) (p : ℂ[X]) :
    (aeval A p).det = ∏ i, p.eval (spectrum A i) := by
  let P (q : ℂ[X]) := (aeval A q).det = ∏ i, q.eval (spectrum A i)
  have hmul (q r : ℂ[X]) (h : P q) (k : P r) : P (q*r) := by
    unfold P at *
    rw [map_mul, det_mul, h, k, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => eval_mul.symm
  have hC (z : ℂ) : P (C z) := by
    simp [P, aeval_C, Algebra.algebraMap_eq_smul_one, det_smul]
  have hlin (z : ℂ) : P (X - C z) := by
    unfold P
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      ← neg_sub (z • (1:Sq)) A, det_neg, Hermitization.shift_det]
    simp only [eval_sub, eval_X, eval_C]
    simp_rw [show ∀ a : ℂ, a-z = (-1)*(z-a) from fun a => by ring]
    rw [prod_mul_distrib, prod_const, card_univ]
  have hprod (s : Multiset ℂ) : P ((s.map fun z => X - C z).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp [P]
    | @cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hmul _ _ (hlin z) ih
  change P p
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact hmul _ _ (hC _) (hprod _)

theorem reverse_eval (A : Sq) (z : ℂ) :
    A.charpolyRev.eval z = (1 - z • A).det := by
  rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, mul_comm z]

theorem power_product (A : Sq) (k : ℕ) (z : ℂ) :
    (A^k).charpolyRev.eval z = ∏ i, (1 - (spectrum A i)^k*z) := by
  rw [reverse_eval]
  have h := polynomial_det A (1-C z * X^k)
  simpa only [map_sub, map_one, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    map_pow, aeval_X, Matrix.smul_mul, Matrix.one_mul, eval_sub, eval_one,
    eval_mul, eval_C, eval_pow, eval_X, mul_comm z] using h

theorem product {n : ℕ} (ω : Ω n) (z : ℂ) :
    (matrix ω).charpolyRev.eval z = ∏ i, (1 - ModelEdge.eig ω i*z) := by
  simpa only [pow_one, ModelEdge.eig] using power_product (matrix ω) 1 z

theorem coeff_one_product (s : Finset (Fin n)) (f : Fin n → ℂ) :
    (∏ i ∈ s, (1 - C (f i)*X)).coeff 1 = -∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, sub_mul, one_mul, mul_assoc, coeff_sub, ih,
      coeff_C_mul, coeff_X_mul _ 0, coeff_zero_eq_eval_zero, eval_prod]
    simp
    ring

theorem sum_powers (A : Sq) (k : ℕ) :
    ∑ i, (spectrum A i)^k = (A^k).trace := by
  have hh : (A^k).charpolyRev = ∏ i, (1 - C ((spectrum A i)^k)*X) := by
    apply Polynomial.funext
    intro z
    simp only [power_product, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  have h := Matrix.coeff_charpolyRev_eq_neg_trace (A^k)
  rw [hh, coeff_one_product] at h
  exact neg_injective h

theorem powers (ω : Ω n) (k : ℕ) :
    ∑ i, (ModelEdge.eig ω i)^k = ((matrix ω)^k).trace :=
  sum_powers (matrix ω) k

/-- If a differentiable multiple of the reverse characteristic polynomial
is injective with nonzero derivative on the disk, it contains at most
one reciprocal eigenvalue, counting multiplicities. -/
theorem at_most_one (n : ℕ) (ω : Ω n) {r : ℝ} (hr : 0 < r)
    (F H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (he : ∀ z, F z = ((matrix ω).charpolyRev.eval z) * H z)
    (hi : Set.InjOn F (Metric.closedBall 0 r)) (hs : ∀ z, ‖z‖ ≤ r → deriv F z ≠ 0) :
    ModelEdge.radius ω 1 ≤ 1 / r := by
  by_cases hn : 1 < n
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1,hn⟩
    have hba : b ≠ a := by simp [a,b]
    rw [ModelEdge.radius, dif_pos hn]
    by_contra! hb
    change 1 / r < ‖ModelEdge.eig ω b‖ at hb
    have ha := hb.trans_le (ordered (matrix ω) (show a ≤ b from by simp [a,b]))
    let t (j : Fin n) := (ModelEdge.eig ω j)⁻¹
    let f (j : Fin n) (z : ℂ) := 1 - ModelEdge.eig ω j * z
    have roots (j : Fin n) (hj : 1 / r < ‖ModelEdge.eig ω j‖) :
        t j ∈ Metric.closedBall (0:ℂ) r ∧ f j (t j) = 0 ∧ F (t j) = 0 := by
      have hj' := (one_div_pos.mpr hr).trans hj
      have hz := norm_pos_iff.mp hj'
      have hf : f j (t j) = 0 := by simp [f, t, hz]
      refine ⟨?_, hf, ?_⟩
      · unfold t
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv, ← one_div, div_le_iff₀ hj',
          mul_comm]
        exact ((div_lt_iff₀ hr).mp hj).le
      · rw [he, product, prod_eq_zero (mem_univ j) hf, zero_mul]
    obtain ⟨ha',hfa,hFa⟩ := roots a ha
    obtain ⟨hb',hfb,hFb⟩ := roots b hb
    have heq : t a = t b := hi ha' hb' (hFa.trans hFb.symm)
    rw [← heq] at hfb
    let W (z : ℂ) := (∏ i ∈ univ.erase a, f i z) * H z
    have hw : W (t a) = 0 := by
      unfold W
      rw [prod_eq_zero (mem_erase.mpr ⟨hba,mem_univ _⟩) hfb, zero_mul]
    have hdf (j : Fin n) : Differentiable ℂ (f j) := by unfold f; fun_prop
    have hdW : Differentiable ℂ W :=
      (Differentiable.fun_finsetProd (f := f) (u := univ.erase a) (fun j _ => hdf j)).mul hH
    have hFW : F = fun z => f a z * W z := by
      ext z : 1
      unfold W
      rw [he, product, ← mul_assoc, mul_prod_erase _ (fun j => f j z) (mem_univ a)]
    rw [Metric.mem_closedBall, dist_zero_right] at ha'
    apply hs (t a) ha'
    rw [hFW, deriv_fun_mul (hdf a (t a)) (hdW (t a)), hfa, hw, mul_zero, zero_mul, add_zero]
  · rw [ModelEdge.radius, dif_neg hn]
    positivity

end SpectralEdge.EigenChar
end
