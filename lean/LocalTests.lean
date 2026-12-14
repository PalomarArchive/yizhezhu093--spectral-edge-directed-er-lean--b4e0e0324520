module

public import CouplingLimit

/-!
# Comparing a finite probability space with a tree by local tests

For a tree τ, C τ is its finite-depth cylinder and E τ is its matching
event on the finite space. For a fixed finite sample ω there is at most
one matching cylinder. The kernel below transports at most one unit of
mass at either end. This is enough even when some pattern probabilities
at finite size are larger than their limiting probabilities.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.LocalTests
open MeasureTheory Filter Topology Set
variable {W T : Type} [MeasurableSpace W] [MeasurableSpace T]
  {P : Measure W} {Q : Measure T}

structure Test (P : Measure W) (Q : Measure T) where
  C : T → Set T
  E : T → Set W
  meas : ∀ τ, MeasurableSet (C τ)
  pos : ∀ τ, 0 < Q.real (C τ)
  sameC : ∀ τ σ, σ ∈ C τ → C τ = C σ
  sameE : ∀ τ σ, σ ∈ C τ → E τ = E σ
  disjoint : ∀ τ σ, σ ∉ C τ → Disjoint (E τ) (E σ)

namespace Test
variable (A : Test P Q)

def den (τ : T) := max (Q.real (A.C τ)) (P.real (A.E τ))

def K (ω : W) (τ : T) : ℝ :=
  (A.E τ).indicator (fun _ => 1 / A.den τ) ω

def mass (τ : T) := P.real (A.E τ) / A.den τ

theorem den_pos (τ : T) : 0 < A.den τ :=
  (A.pos τ).trans_le (le_max_left _ _)

theorem nonneg (ω : W) (τ : T) : 0 ≤ A.K ω τ :=
  indicator_nonneg (fun _ _ => (one_div_pos.mpr (A.den_pos τ)).le) _

variable [IsProbabilityMeasure Q]

theorem column (ω : W) : Integrable (A.K ω) Q ∧ (∫ τ, A.K ω τ ∂Q) ≤ 1 := by
  by_cases h : ∃ τ, ω ∈ A.E τ
  · obtain ⟨τ, hτ⟩ := h
    have he : A.K ω = (A.C τ).indicator (fun _ => 1 / A.den τ) := by
      funext σ
      by_cases hs : σ ∈ A.C τ
      · rw [K, indicator_of_mem hs, ← A.sameE τ σ hs, indicator_of_mem hτ,
          den, den, ← A.sameC τ σ hs, ← A.sameE τ σ hs]
      · have hn : ω ∉ A.E σ := (Set.disjoint_left.mp (A.disjoint τ σ hs) hτ)
        rw [K, indicator_of_notMem hs, indicator_of_notMem hn]
    rw [he]
    refine ⟨(integrable_const _).indicator (A.meas τ), ?_⟩
    rw [integral_indicator_const _ (A.meas τ), smul_eq_mul, ← mul_div_assoc, mul_one]
    exact (div_le_one (A.den_pos τ)).mpr (le_max_left _ _)
  · push_neg at h
    have he : A.K ω = fun _ => 0 := funext fun τ => indicator_of_notMem (h τ) _
    rw [he]
    exact ⟨integrable_zero _ _ _, by simp⟩

variable [Fintype W] [MeasurableSingletonClass W]

omit [IsProbabilityMeasure Q] in
theorem row (τ : T) : (∫ ω, A.K ω τ ∂P) = A.mass τ := by
  rw [show (fun ω => A.K ω τ) = (A.E τ).indicator (fun _ => 1 / A.den τ) from rfl,
    integral_indicator_const _ (Set.to_countable _).measurableSet, smul_eq_mul,
    ← mul_div_assoc, mul_one, mass]

omit [Fintype W] [MeasurableSingletonClass W] [IsProbabilityMeasure Q] in
theorem mass_bounds (τ : T) : 0 ≤ A.mass τ ∧ A.mass τ ≤ 1 :=
  ⟨div_nonneg measureReal_nonneg (A.den_pos τ).le,
   (div_le_one (A.den_pos τ)).mpr (le_max_right _ _)⟩

variable [IsProbabilityMeasure P]

theorem fold (X : W → ℝ) :
    Integrable (fun τ => ∫ ω, X ω * A.K ω τ ∂P) Q ∧
    (∫ τ, ∫ ω, X ω * A.K ω τ ∂P ∂Q) =
      ∫ ω, X ω * (∫ τ, A.K ω τ ∂Q) ∂P := by
  simp_rw [integral_fintype (μ := P) Integrable.of_finite, smul_eq_mul]
  have hi (ω : W) : Integrable (fun τ => P.real {ω} * (X ω * A.K ω τ)) Q :=
    ((A.column ω).1.const_mul _).const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]

theorem int_mass : Integrable A.mass Q := by
  simpa only [one_mul, A.row] using (A.fold (fun _ => 1)).1

end Test
end SpectralEdge.LocalTests
end
