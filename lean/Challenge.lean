module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Challenge: The spectral edge of sparse directed Erdős–Rényi graphs

Self-contained Mathlib-only statement of the main results of
Simon Coste and Yizhe Zhu, *The spectral edge of sparse directed Erdős–Rényi graphs*
(Theorem 1, the Spectral Edge Corollary, eq. (1.6) on the atom at zero,
rotational invariance, and an unconditional proof of the Sah–Sahasrabudhe–Sawhney
limiting empirical spectral distribution theorem for fixed `d > 1`).

For each `n : ℕ`, `A_n` is an `n × n` matrix with independent `Ber(d/n)` entries
(clipped to `[0, 1]` for the finitely many `n < d`, which has no effect on limits).
Its eigenvalues `eig ω : Fin n → ℂ` are all `n` roots of `A_n.charpoly`,
counted with algebraic multiplicity and ordered by decreasing modulus.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Challenge

open MeasureTheory Filter Topology Polynomial
open scoped ENNReal

section Model

/-- Sample space of `n × n` Boolean adjacency matrices. -/
abbrev Ω (n : ℕ) := (Fin n × Fin n) → Bool

/-- Edge probability `d / n`, clipped to `[0, 1]` for finitely many small `n`. -/
def prob (d : ℝ) (n : ℕ) : ℝ := max 0 (min 1 (d / n))

/-- Single-entry Bernoulli measure on `Bool`. -/
def bit (d : ℝ) (n : ℕ) : Measure Bool :=
  ENNReal.ofReal (prob d n) • Measure.dirac true +
  ENNReal.ofReal (1 - prob d n) • Measure.dirac false

/-- Product Bernoulli law on `n × n` matrices with independent `Ber(d/n)` entries. -/
def law (d : ℝ) (n : ℕ) : Measure (Ω n) :=
  Measure.pi (fun _ : Fin n × Fin n => bit d n)

/-- The `n × n` complex adjacency matrix corresponding to `ω : Ω n`. -/
def matrix {n : ℕ} (ω : Ω n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if ω (i, j) then 1 else 0

open Classical in
/-- Characteristic roots sorted by decreasing modulus, with algebraic multiplicity. -/
def sortedRoots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : List ℂ :=
  A.charpoly.roots.toList.mergeSort (fun z w => decide (‖w‖ ≤ ‖z‖))

theorem sortedRoots_length {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (sortedRoots A).length = n := by
  have hs := (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hs
  have hm : (sortedRoots A : Multiset ℂ) = A.charpoly.roots :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)
  exact (congrArg Multiset.card hm).trans hs.symm

/-- Eigenvalues of `A`, counted with algebraic multiplicity and ordered by decreasing modulus. -/
def spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  (sortedRoots A).get (Fin.cast (sortedRoots_length A).symm i)

/-- Ordered eigenvalues of the random matrix `A_n(ω)`. -/
def eig {n : ℕ} (ω : Ω n) : Fin n → ℂ :=
  spectrum (matrix ω)

/-- Zero-based `j`-th largest eigenvalue modulus (so `j = 0` is `|λ₁|`, `j = 1` is `|λ₂|`). -/
def radius {n : ℕ} (ω : Ω n) (j : ℕ) : ℝ :=
  if h : j < n then ‖eig ω ⟨j, h⟩‖ else 0

/-- Fraction of eigenvalues with modulus strictly exceeding `r`, with algebraic multiplicity. -/
def proportion {n : ℕ} (r : ℝ) (ω : Ω n) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n => r < ‖eig ω i‖)).card : ℝ) / n

/-- Weak convergence in probability of the empirical spectral measure `μ_{A_n}` to `μ`
against all bounded continuous complex test functions `f ∈ C_b(ℂ)`. -/
def WeakConvInProb (d : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ f : ℂ → ℂ, Continuous f → (∃ C : ℝ, ∀ w : ℂ, ‖f w‖ ≤ C) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω |
      ε < ‖(∑ i : Fin n, f (eig ω i)) / (n : ℂ) - ∫ z, f z ∂μ‖}) atTop (𝓝 0)

/-- Topological support of a Borel measure on `ℂ`. -/
def supported (μ : Measure ℂ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)

/-- Rotational invariance of a Borel measure on `ℂ`. -/
def rotational (μ : Measure ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ S : Set ℂ, IsOpen S →
    μ ((fun z : ℂ => u * z) ⁻¹' S) = μ S

end Model

/-- **Limiting empirical spectral measure (Sah–Sahasrabudhe–Sawhney, `d > 1`)**:
there exists a unique deterministic probability measure `μ` on `ℂ` such that
the empirical spectral measure of `A_n` converges weakly in probability to `μ`. -/
theorem unique_limit {d : ℝ} (hd : 1 < d) :
    ∃! μ : Measure ℂ, IsProbabilityMeasure μ ∧ WeakConvInProb d μ := by
  sorry

/-- **Theorem 1 (Support of the limiting measure)**:
the topological support of the limiting empirical spectral measure `μ_d`
is the closed disk `overline{D}(0, √d)`, with maximum modulus `√d`. -/
theorem theorem_one {d : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hd : 1 < d) (hw : WeakConvInProb d μ) :
    {z : ℂ | supported μ z} = Metric.closedBall 0 (Real.sqrt d) ∧
    IsGreatest ((fun z : ℂ => ‖z‖) '' {z | supported μ z}) (Real.sqrt d) := by
  sorry

/-- **Corollary (Spectral edge, 1-based indexing)**:
for every fixed `j ≥ 2`, the `j`-th largest eigenvalue modulus `|λ_j(A_n)|`
converges in probability to `√d`. -/
theorem spectral_edge {d : ℝ} (hd : 1 < d) {j : ℕ} (hj : 2 ≤ j)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => law d n {ω | ε < |radius ω (j - 1) - Real.sqrt d|}) atTop (𝓝 0) := by
  sorry

/-- **Positive proportion outside every smaller disk**:
for every `r < √d`, there is a constant `b > 0` such that at least a fraction `b`
of the eigenvalues of `A_n` have modulus strictly greater than `r` with high probability. -/
theorem positive_proportion {d : ℝ} (hd : 1 < d) {r : ℝ} (hr : r < Real.sqrt d) :
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0) := by
  sorry

/-- **Atom at zero lower bound (eq. 1.6)**:
the limiting empirical spectral measure satisfies `μ_d({0}) ≥ exp(-d)`. -/
theorem zero_atom {d : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hd : 1 < d) (hw : WeakConvInProb d μ) :
    ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} := by
  sorry

/-- **Rotational invariance**:
the limiting empirical spectral measure `μ_d` is rotationally invariant. -/
theorem rotational_invariance {d : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hd : 1 < d) (hw : WeakConvInProb d μ) :
    rotational μ := by
  sorry

end SpectralEdge.Challenge
end
