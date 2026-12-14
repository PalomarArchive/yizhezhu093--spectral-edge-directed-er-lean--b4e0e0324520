module

public import LocalTests

/-! An explicit comparison of expectations, with both error terms. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.LocalTests.Test
open MeasureTheory Filter Topology Set

variable {W T : Type} [MeasurableSpace W] [MeasurableSpace T]
  [Fintype W] [MeasurableSingletonClass W] {P : Measure W} {Q : Measure T}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Test P Q)
  {X : W → ℝ} {Y e : T → ℝ} {B : ℝ}

theorem lower (hx : ∀ ω, |X ω| ≤ B) (hy : ∀ τ, |Y τ| ≤ B)
    (iy : Integrable Y Q) (ie : Integrable e Q) (he : ∀ τ, 0 ≤ e τ)
    (hm : ∀ τ ω, ω ∈ A.E τ → |X ω - Y τ| ≤ e τ) :
    (∫ τ, Y τ ∂Q) - 2 * B * (1 - ∫ τ, A.mass τ ∂Q) - (∫ τ, e τ ∂Q) ≤
      ∫ ω, X ω ∂P := by
  let Z := fun ω => X ω + B
  have hz (ω) : 0 ≤ Z ω := by
    unfold Z
    linarith [(abs_le.mp (hx ω)).1]
  have hp (τ) : Y τ + B - 2*B*(1 - A.mass τ) - e τ ≤
      ∫ ω, Z ω * A.K ω τ ∂P := by
    have h1 : 0 ≤ 1 - A.mass τ := sub_nonneg.mpr (A.mass_bounds τ).2
    calc
      _ ≤ (Y τ + B - e τ) * A.mass τ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp (hy τ)).2) h1, mul_nonneg (he τ) h1]
      _ = ∫ ω, (Y τ + B - e τ) * A.K ω τ ∂P := by rw [integral_const_mul, A.row]
      _ ≤ _ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro ω
        by_cases h : ω ∈ A.E τ
        · refine mul_le_mul_of_nonneg_right ?_ (A.nonneg ω τ)
          dsimp [Z]
          linarith [(abs_le.mp (hm τ ω h)).1]
        · simp [K, indicator_of_notMem h]
  have h := integral_mono (((iy.add (integrable_const B)).sub
    (((integrable_const 1).sub A.int_mass).const_mul (2*B))).sub ie) (A.fold Z).1 hp
  have hu : (∫ ω, Z ω * (∫ τ, A.K ω τ ∂Q) ∂P) ≤ (∫ ω, X ω ∂P) + B := by
    have hl (ω) : Z ω * (∫ τ, A.K ω τ ∂Q) ≤ Z ω :=
      mul_le_of_le_one_right (hz ω) (A.column ω).2
    refine (integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hl).trans_eq ?_
    unfold Z
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [(A.fold Z).2] at h
  have h' := h.trans hu
  have i1 : Integrable (fun τ => Y τ + B) Q := iy.add (integrable_const B)
  have i2 : Integrable (fun τ => 2 * B * (1 - A.mass τ)) Q :=
    ((integrable_const 1).sub A.int_mass).const_mul (2*B)
  have i3 : Integrable (fun τ => Y τ + B - 2 * B * (1 - A.mass τ)) Q := i1.sub i2
  rw [integral_sub i3 ie, integral_sub i1 i2,
    integral_add iy (integrable_const B), integral_const_mul,
    integral_sub (integrable_const 1) A.int_mass] at h'
  simp only [integral_const, probReal_univ, one_smul] at h'
  linarith only [h']

theorem estimate (hx : ∀ ω, |X ω| ≤ B) (hy : ∀ τ, |Y τ| ≤ B)
    (iy : Integrable Y Q) (ie : Integrable e Q) (he : ∀ τ, 0 ≤ e τ)
    (hm : ∀ τ ω, ω ∈ A.E τ → |X ω - Y τ| ≤ e τ) :
    |(∫ ω, X ω ∂P) - ∫ τ, Y τ ∂Q| ≤
      2 * B * (1 - ∫ τ, A.mass τ ∂Q) + ∫ τ, e τ ∂Q := by
  have hl := A.lower hx hy iy ie he hm
  have hu := A.lower (X := fun ω => -X ω) (Y := fun τ => -Y τ)
    (fun ω => by simpa using hx ω) (fun τ => by simpa using hy τ) iy.neg ie he
    (fun τ ω h => by rw [neg_sub_neg, abs_sub_comm]; exact hm τ ω h)
  rw [integral_neg, integral_neg] at hu
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

end SpectralEdge.LocalTests.Test
end
