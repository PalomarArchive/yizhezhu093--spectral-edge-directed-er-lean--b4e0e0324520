module

public import PruneOscillation
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! ## A favorable phase at each radius

Apply the Cauchy integral estimate at zero to the polynomial
∏ᵢ (r−λᵢu). At a maximizer on the unit circle its modulus is at
least r to the power m. This works on every circle, including those
through an eigenvalue, without integrating a logarithmic singularity.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Initialization
open Metric Matrix Hermitization Real
open scoped Real

variable {m : ℕ} {r η : ℝ}

private theorem max_phase {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖f 0‖ ≤ ‖f u‖ := by
  have hs : (sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn hs
    hf.continuous.norm.continuousOn
  refine ⟨u,by simpa using hu,?_⟩
  have h := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun w : ℂ => (w-0)⁻¹ • f w) (c := (0:ℂ)) (C := ‖f u‖)
    (show (0:ℝ) ≤ 1 by norm_num) (by
      intro w hw
      have hw' : ‖w‖ = 1 := by simpa using hw
      simpa [norm_smul,hw'] using (show ‖f w‖ ≤ ‖f u‖ from hm hw))
  rw [(hf.differentiableOn).circleIntegral_sub_inv_smul
    (mem_ball_self (by norm_num : (0:ℝ) < 1)), norm_smul, norm_mul, Complex.norm_I,
    mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    mul_one] at h
  norm_num at h
  exact le_of_mul_le_mul_left h Real.two_pi_pos

theorem phase_det (A : Matrix (Fin m) (Fin m) ℂ) (hr : 0 < r) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ r^m ≤ ‖(A - ((r:ℂ)*v) • 1).det‖ := by
  let f (u : ℂ) := ∏ i, ((r:ℂ) - Eigenlists.spectrum A i * u)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  obtain ⟨u,hu,h⟩ := max_phase hf
  have h0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hf0 : ‖f 0‖ = r^m := by simp [f,norm_pow,abs_of_pos hr]
  refine ⟨u⁻¹,by simp [hu],?_⟩
  rw [shift_norm,← hf0]
  apply h.trans
  rw [show f u = _ from rfl]
  unfold f
  rw [norm_prod]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  conv_rhs => rw [← mul_one ‖_‖, ← hu, ← norm_mul]
  rw [sub_mul,mul_assoc,inv_mul_cancel₀ h0,mul_one]

theorem phase_potential (A : Matrix (Fin m) (Fin m) ℂ) (hm : 0 < m) (hr : 0 < r)
    (η : ℝ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ Real.log r ≤ Jacobi.potential (A - ((r:ℂ)*v) • 1) η := by
  obtain ⟨v,hv,hd⟩ := phase_det A hr
  refine ⟨v,hv,?_⟩
  let B := A - ((r:ℂ)*v) • 1
  rw [det_singular] at hd
  have hn : ∀ i ∈ Finset.univ, singular B i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp ((pow_pos hr m).trans_le hd).ne'
  have hh := Real.log_le_log (pow_pos hr m) hd
  rw [Real.log_pow,Real.log_prod hn,mul_comm] at hh
  rw [Jacobi.potential,le_div_iff₀ (by positivity : (0:ℝ) < m)]
  exact hh.trans (Finset.sum_le_sum fun i hi => Regularized.lower η (hn i hi))

end SpectralEdge.Initialization
end
