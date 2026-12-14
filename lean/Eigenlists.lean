module

public import OrderStatistics
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.List.Sort

@[expose] public section

open MeasureTheory Filter Polynomial
open scoped Topology
namespace SpectralEdge.Eigenlists
open OrderStatistics
noncomputable section
open Classical in
section

variable {n : ℕ}

/-!
## Finite matrices: constructing the ordered spectrum and counting zero roots

The list is obtained by sorting **all** roots of the characteristic
polynomial, never the set of distinct roots. Equal moduli need not be
ordered canonically. Row factorization of the characteristic determinant
gives the deterministic estimate for the atom at zero.
-/

def larger (z w : ℂ) : Prop := ‖w‖ ≤ ‖z‖

def sortedRoots (A : Matrix (Fin n) (Fin n) ℂ) : List ℂ :=
  A.charpoly.roots.toList.mergeSort (fun z w => decide (larger z w))

theorem sortedRoots_multiset (A : Matrix (Fin n) (Fin n) ℂ) :
    (sortedRoots A : Multiset ℂ) = A.charpoly.roots := by
  exact (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)

theorem sortedRoots_length (A : Matrix (Fin n) (Fin n) ℂ) : (sortedRoots A).length = n := by
  have hs := (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hs
  exact (congrArg Multiset.card (sortedRoots_multiset A)).trans hs.symm

def spectrum (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  (sortedRoots A).get (Fin.cast (sortedRoots_length A).symm i)

theorem ordered (A : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (fun i => ‖spectrum A i‖) := by
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · exact le_of_eq (by rw [h])
  · have hc : List.Pairwise (fun z w => decide (larger z w) = true) (sortedRoots A) :=
      List.pairwise_mergeSort
        (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
        (fun a b => by
          rcases le_total ‖b‖ ‖a‖ with h | h
          · simp [decide_eq_true (show larger a b from h)]
          · simp [decide_eq_true (show larger b a from h)]) _
    have hlt := List.pairwise_iff_get.mp hc _ _ ((Fin.cast_lt_cast (sortedRoots_length A).symm).mpr h)
    exact of_decide_eq_true hlt

theorem spectrum_roots (A : Matrix (Fin n) (Fin n) ℂ) :
    (List.ofFn (spectrum A) : Multiset ℂ) = A.charpoly.roots := by
  have hc : List.ofFn (spectrum A) = sortedRoots A :=
    (List.ofFn_congr (sortedRoots_length A) (sortedRoots A).get).symm.trans (List.ofFn_get _)
  rw [hc, sortedRoots_multiset]

theorem spectrum_multiset (A : Matrix (Fin n) (Fin n) ℂ) :
    (Finset.univ : Finset (Fin n)).val.map (spectrum A) = A.charpoly.roots := by
  have he := spectrum_roots A
  rwa [List.ofFn_eq_map, ← Multiset.map_coe, ← Finset.val_univ_fin] at he

theorem spectrum_sum (A : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) :
    ∑ i, f (spectrum A i) = (A.charpoly.roots.map f).sum := by
  rw [← spectrum_roots, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn]
  rfl

theorem multiplicity (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (Finset.univ.filter (fun i : Fin n => spectrum A i = z)).card =
      A.charpoly.rootMultiplicity z := by
  rw [← Polynomial.count_roots, ← spectrum_multiset, Multiset.count_map]
  simp only [eq_comm (a := z)]
  rfl

/-- The complex characteristic polynomial factors using the whole list,
each eigenvalue repeated according to algebraic multiplicity. -/
theorem factorization (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly = ∏ i, (X - C (spectrum A i)) := by
  have hs := (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots
  have he := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    A.charpoly_monic hs.symm
  rw [← spectrum_multiset, Multiset.map_map] at he
  exact he.symm

theorem root_iff (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (∃ i : Fin n, spectrum A i = z) ↔ A.charpoly.IsRoot z := by
  rw [← Polynomial.mem_roots A.charpoly_monic.ne_zero, ← spectrum_multiset,
    Multiset.mem_map]
  simp

/-- Extract one factor of X from every identically zero row of A:
in X I - A each such row is just X times the corresponding unit row. -/
theorem zero_rows_dvd (A : Matrix (Fin n) (Fin n) ℂ) :
    (X : ℂ[X]) ^ (Finset.univ.filter (fun i : Fin n => ∀ j, A i j = 0)).card ∣ A.charpoly := by
  let p (i : Fin n) := ∀ j, A i j = 0
  let v (i : Fin n) : ℂ[X] := if p i then X else 1
  let B : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => if p i then (if i = j then 1 else 0) else A.charmatrix i j
  have hm : A.charmatrix = Matrix.of (fun i j => v i * B i j) := by
    ext i j : 1
    by_cases hi : p i
    · simp only [v, B, Matrix.of_apply, if_pos hi, Matrix.charmatrix_apply,
        hi j, map_zero, sub_zero, Matrix.diagonal_apply]
      split <;> simp
    · simp [v, B, hi]
  have he : ∏ i, v i = X ^ (Finset.univ.filter p).card := by
    rw [← Finset.prod_const, Finset.prod_filter]
  refine ⟨B.det, ?_⟩
  rw [Matrix.charpoly, hm, Matrix.det_mul_column, he]

theorem zero_rows_le (A : Matrix (Fin n) (Fin n) ℂ) :
    (Finset.univ.filter (fun i : Fin n => ∀ j, A i j = 0)).card ≤
      (Finset.univ.filter (fun i : Fin n => spectrum A i = 0)).card := by
  rw [multiplicity, le_rootMultiplicity_iff A.charpoly_monic.ne_zero, map_zero, sub_zero]
  exact zero_rows_dvd A

variable {Ω : Type*}

def spectra (A : ∀ m : ℕ, Ω → Matrix (Fin m) (Fin m) ℂ) : Lists Ω :=
  fun m ω => spectrum (A m ω)

theorem sorted_spectra (A : ∀ m : ℕ, Ω → Matrix (Fin m) (Fin m) ℂ) :
    Sorted (spectra A) := fun m ω => ordered (A m ω)

theorem empirical_roots (A : ∀ m : ℕ, Ω → Matrix (Fin m) (Fin m) ℂ)
    (f : ℂ → ℝ) (m : ℕ) (ω : Ω) :
    empirical (spectra A) f m ω = ((A m ω).charpoly.roots.map f).sum / (m : ℝ) := by
  exact congrArg (fun z : ℝ => z / (m : ℝ)) (spectrum_sum (A m ω) f)

theorem zero_rows_fraction (A : ∀ m : ℕ, Ω → Matrix (Fin m) (Fin m) ℂ)
    (m : ℕ) (ω : Ω) :
    ((Finset.univ.filter (fun i : Fin m => ∀ j, A m ω i j = 0)).card : ℝ) / (m : ℝ)
      ≤ fraction (spectra A) {0} m ω := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  exact_mod_cast zero_rows_le (A m ω)

theorem zero_atom [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (A : ∀ m : ℕ, Ω → Matrix (Fin m) (Fin m) ℂ)
    (d : ℝ) (hw : WeakInProbability P (spectra A) μ)
    (hconv : TendstoInMeasure P (fun m ω =>
      ((Finset.univ.filter (fun i : Fin m => ∀ j, A m ω i j = 0)).card : ℝ) / (m : ℝ))
        atTop (fun _ => Real.exp (-d))) :
    Real.exp (-d) ≤ μ.real {0} :=
  zero_atom_of_count hw
    (fun m ω => (Finset.univ.filter (fun i : Fin m => ∀ j, A m ω i j = 0)).card)
    _ (zero_rows_fraction A) hconv

end
end
end SpectralEdge.Eigenlists
