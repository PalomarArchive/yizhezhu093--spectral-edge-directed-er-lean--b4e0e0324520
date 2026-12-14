module

public import SeparationDisks
public import SVFrobenius

/-! ## Uniform separation for every Boolean square submatrix

The determinant costs at most k times the negative logarithm of
the distance to the spectrum. All but one of its singular-value
factors are bounded by the Frobenius norm. This yields an estimate
with exponent cubic in the order, simultaneously at all sizes.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Separation
open Matrix Finset MeasureTheory Bernoulli ModelMoment SingularUpdate

variable {k s : ℕ} {z : ℂ}

theorem entry_bound (ω : Ω k) (z : ℂ) (i j : Fin k) :
    ‖shifted z ω i j‖ ≤ 1 + ‖z‖ := by
  rw [shifted,Matrix.sub_apply]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · unfold Bernoulli.matrix
    split <;> simp
  · rw [Matrix.smul_apply,Matrix.one_apply]
    split <;> simp

theorem frob_bound (ω : Ω k) (z : ℂ) :
    ∑ i, energy (shifted z ω i) ≤ ((k:ℝ) * (1+‖z‖))^2 := by
  calc
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1+‖z‖)^2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (entry_bound ω z i j) 2
    _ = _ := by simp; ring

theorem sv_bound (ω : Ω k) (z : ℂ) (i : Fin k) :
    sv (shifted z ω) i ≤ Real.exp ((k:ℝ) * (1+‖z‖)) := by
  have h := frob_bound ω z
  rw [SingularUpdate.singular_sum] at h
  have he : sv (shifted z ω) i ^ 2 ≤ ((k:ℝ) * (1+‖z‖))^2 := by
    rw [← singular_fin]
    exact (single_le_sum (f := fun j : Fin k => singular (shifted z ω) j.val ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  apply (le_of_sq_le_sq he (by positivity)).trans
  linarith [Real.add_one_le_exp ((k:ℝ) * (1+‖z‖))]

private theorem det_bound (ω : Ω k) (z : ℂ) (i : Fin k) :
    ‖(shifted z ω).det‖ ≤ sv (shifted z ω) i * Real.exp ((k:ℝ)^2 * (1+‖z‖)) := by
  rw [det_sv, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  apply mul_le_mul_of_nonneg_left _ (sv_nonneg _ _)
  apply (prod_le_prod₀ (fun _ _ => sv_nonneg _ _) (fun j _ => sv_bound ω z j)).trans
  rw [prod_const, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [sq, mul_assoc (k:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_univ ((univ : Finset (Fin k)).erase i)).trans_eq
    (Fintype.card_fin k)

private theorem small_sv (ω : Ω k) (hk : 0 < k)
    (hd : ∀ i : Fin k, radius s k ≤ ‖z - Eigenlists.spectrum (matrix ω) i‖)
    (i : Fin k) :
    1 ≤ Real.exp (((s:ℝ)+3+‖z‖)*(k:ℝ)^3) * sv (shifted z ω) i := by
  have hdet : radius s k ^ k ≤ ‖(shifted z ω).det‖ := by
    rw [shifted, Hermitization.shift_norm]
    simpa [radius] using (prod_le_prod₀ (s := univ) (fun (_ : Fin k) _ => (Real.exp_pos _).le)
      (fun i _ => hd i))
  have hb := hdet.trans (det_bound ω z i)
  unfold radius at hb
  rw [← Real.exp_nat_mul, mul_comm (sv (shifted z ω) i)] at hb
  have he : 1 ≤ Real.exp (-(k * (-(s:ℝ)-2*(k:ℝ)^2))) *
      (Real.exp ((k:ℝ)^2 * (1+‖z‖)) * sv (shifted z ω) i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, ← Real.exp_add] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (sv_nonneg _ _)
  apply Real.exp_le_exp.mpr
  have hn : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℝ)^2 ≤ (k:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg (k:ℝ))]
  have h₁ : (k:ℝ) ≤ (k:ℝ)^3 := le_trans (by nlinarith : (k:ℝ) ≤ (k:ℝ)^2) h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg z), h₂]

theorem coordinate_bound (M : Mat k k) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i, 1 ≤ a * sv M i) (x : Vec k) (j : Fin k) :
    ‖x j‖ ≤ a * ∑ i, ‖(M *ᵥ x) i‖ := by
  have hb : energy x ≤ a ^ 2 * energy (M *ᵥ x) := by
    rw [energy_decomp, ← energy_coords M x, energy, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc, ← sv_sq, ← mul_pow]
    exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (one_le_pow₀ (hs i))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, mul_pow]
  apply (single_le_sum (f := fun i => Complex.normSq (x i))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ j)).trans
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp_rw [energy, Complex.normSq_eq_norm_sq]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem square : ∀ᵐ z : ℂ ∂volume, ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, 0 < k → ∀ ω : Ω k, ∀ v : Fin k → ℂ, ∀ i,
      ‖v i‖ ≤ Real.exp (C*(k:ℝ)^3) * ∑ j, ‖(shifted z ω *ᵥ v) j‖ := by
  filter_upwards [avoids] with z hz
  obtain ⟨s,hs⟩ := hz
  refine ⟨(s:ℝ)+3+‖z‖, by positivity, fun k hk ω v i => ?_⟩
  exact coordinate_bound _ (Real.exp_pos _).le (small_sv ω hk (hs k ω)) v i

end SpectralEdge.Separation
end
