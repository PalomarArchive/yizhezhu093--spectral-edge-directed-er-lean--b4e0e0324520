module

public import GreenBounds

/-!
# Comparing Green entries through local cutoffs

The two finite matrices may have different sizes. A cutoff J maps the
column space of the second dilation into the first. Its defect H_A J − J H_B
is supported on the crossing edges when the identified interiors agree.
The estimates below require only conditions on the cutoffs and the matrices;
there is no hypothesis on convergence or closeness of the Green functions.
-/

@[expose] public section

namespace SpectralEdge.LocalGreen
open Matrix BlockGreen
noncomputable section

variable {n m : ℕ} {η : ℝ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Cut (n m : ℕ) := Matrix (Doubled n) (Doubled m) ℂ

theorem column_energy (A : Mat n) (hη : 0 < η) (j : Doubled n) :
    (∑ x, ‖G A η x j‖^2) ≤ 1 / η^2 := by
  have h := energy_inverse A hη (Pi.single j 1)
  rw [energy_unit, Matrix.mulVec_single_one] at h
  rw [le_div_iff₀ (sq_pos_of_pos hη), mul_comm]
  exact h

theorem row_energy (A : Mat n) (hη : 0 < η) (i : Doubled n) :
    (∑ x, ‖G A η i x‖^2) ≤ 1 / η^2 := by
  let e : Doubled n → ℂ := Pi.single i 1
  have he : base A (-η) = (base A η)ᴴ := by
    rw [base_star, base, Complex.ofReal_neg, neg_mul, neg_smul, sub_neg_eq_add]
  have h := energy_base A (-η) ((G A η)ᴴ *ᵥ e)
  rw [he, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, G_mul A hη,
    Matrix.conjTranspose_one, Matrix.one_mulVec, show e = Pi.single i 1 from rfl,
    energy_unit, neg_sq] at h
  have hle := (le_add_of_nonneg_left (energy_nonneg _)).trans_eq h.symm
  rw [le_div_iff₀ (sq_pos_of_pos hη), mul_comm]
  simpa only [Matrix.mulVec_single_one, energy, Matrix.col_apply, Matrix.conjTranspose_apply, norm_star] using hle

def defect (A : Mat n) (B : Mat m) (J : Cut n m) : Cut n m :=
  H A * J - J * H B

/-- A cutoff identifies a specified pair of row and column indices. -/
def Matches (J : Cut n m) (i j : Doubled n) (i' j' : Doubled m) : Prop :=
  (fun y => J i y) = Pi.single i' 1 ∧ (fun x => J x j') = Pi.single j 1

theorem intertwine (A : Mat n) (B : Mat m) (J : Cut n m) (hη : 0 < η) :
    G A η * (defect A B J * G B η) = J * G B η - G A η * J := by
  have he : defect A B J = base A η * J - J * base B η := by
    rw [defect, base, base, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [he, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc J, mul_G B hη,
    Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, G_mul A hη, Matrix.one_mul]

theorem entry_identity (A : Mat n) (B : Mat m) (J : Cut n m) (hη : 0 < η)
    {i j : Doubled n} {i' j' : Doubled m} (hJ : Matches J i j i' j') :
    G B η i' j' - G A η i j = (G A η * (defect A B J * G B η)) i j' := by
  rw [intertwine A B J hη, Matrix.sub_apply]
  have hr : (J * G B η) i j' = G B η i' j' := by
    change (fun y => J i y) ⬝ᵥ (fun y => G B η y j') = _
    rw [hJ.1, single_one_dotProduct]
  have hc : (G A η * J) i j' = G A η i j := by
    change (fun x => G A η i x) ⬝ᵥ (fun x => J x j') = _
    rw [hJ.2, dotProduct_single_one]
  rw [hr,hc]

/-- An entrywise Schur estimate. The square sums are weighted by the
absolute row sums and column sums of the crossing matrix E. -/
theorem crossing_bound (U : Cut n n) (E : Cut n m) (V : Cut m m)
    (i : Doubled n) (j : Doubled m) :
    2 * ‖(U * (E * V)) i j‖ ≤
      (∑ x, (∑ y, ‖E x y‖) * ‖U i x‖^2) +
      (∑ y, (∑ x, ‖E x y‖) * ‖V y j‖^2) := by
  have hsum :
      (∑ x, ∑ y, (‖E x y‖ * ‖U i x‖^2 + ‖E x y‖ * ‖V y j‖^2)) =
      (∑ x, (∑ y, ‖E x y‖) * ‖U i x‖^2) +
      (∑ y, (∑ x, ‖E x y‖) * ‖V y j‖^2) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  rw [← hsum, Matrix.mul_apply]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [norm_mul, norm_mul]
  nlinarith only [mul_nonneg (norm_nonneg (E x y)) (sq_nonneg (‖U i x‖-‖V y j‖))]

variable {ι : Type*} [Fintype ι]

private theorem charge {α : Type*} [Fintype α] (a : ι → ℝ)
    (b : ι → α → ℝ) (v : α → ℝ) (hb : ∀ x, ∑ l, a l * b l x ≤ 1) :
    (∑ l, a l * ∑ x, b l x * v x ^ 2) ≤ ∑ x, v x ^ 2 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hb x)

/-- Weighted comparison, allowing overlapping layers. Each crossing
entry is charged to a row and a column; neither budget may exceed one. -/
theorem weighted (A : Mat n) (B : Mat m) (hη : 0 < η)
    {i j : Doubled n} {i' j' : Doubled m} (J : ι → Cut n m)
    (hJ : ∀ l, Matches (J l) i j i' j') (a : ι → ℝ)
    (ha : ∀ l, 0 ≤ a l) (hs : 0 < ∑ l, a l)
    (hrow : ∀ x, (∑ l, a l * ∑ y, ‖defect A B (J l) x y‖) ≤ 1)
    (hcol : ∀ y, (∑ l, a l * ∑ x, ‖defect A B (J l) x y‖) ≤ 1) :
    ‖G A η i j - G B η i' j'‖ ≤ 1 / (η^2 * ∑ l, a l) := by
  let E (l) := defect A B (J l)
  let u (x) := ‖G A η i x‖
  let v (y) := ‖G B η y j'‖
  let r (l x) := ∑ y, ‖E l x y‖
  let c (l y) := ∑ x, ‖E l x y‖
  let D := ‖G A η i j - G B η i' j'‖
  have h (l : ι) : a l * (2*D) ≤
      a l * (∑ x, r l x * (u x)^2) + a l * (∑ y, c l y * (v y)^2) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ha l)
    rw [show D = _ from norm_sub_rev (G A η i j) (G B η i' j'),
      entry_identity A B _ hη (hJ l)]
    exact crossing_bound _ _ _ _ _
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun l _ => h l)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hh
  have hr := (charge a r u hrow).trans (row_energy A hη i)
  have hc := (charge a c v hcol).trans (column_energy B hη j')
  have ht := hh.trans (add_le_add hr hc)
  rw [div_mul_eq_div_div, le_div_iff₀ hs]
  change D * _ ≤ _
  linarith only [ht]

private theorem disjoint_charge {α : Type*} (P : ι → Finset α)
    (hp : ∀ l k, l ≠ k → Disjoint (P l) (P k))
    (K : ι → ℝ) (hK : ∀ l, 0 < K l) (b : ι → α → ℝ)
    (hb : ∀ l x, b l x ≤ K l) (hz : ∀ l x, x ∉ P l → b l x = 0)
    (x : α) : (∑ l, (1 / K l) * b l x) ≤ 1 := by
  by_cases h : ∃ l, x ∈ P l
  · obtain ⟨l, hl⟩ := h
    rw [Finset.sum_eq_single l]
    · rw [one_div, inv_mul_eq_div]
      exact (div_le_one (hK l)).mpr (hb l x)
    · intro k _ hk
      have hx : x ∉ P k := fun h' => Finset.disjoint_left.mp (hp k l hk) h' hl
      rw [hz k x hx, mul_zero]
    · simp
  · push_neg at h
    exact (Finset.sum_eq_zero (fun l _ => by rw [hz l x (h l), mul_zero])).trans_le
      zero_le_one

/-- Disjoint crossing layers, with an arbitrary positive degree bound K
on each layer. Both supports and the row/column bounds refer only to
the finite defects H_A J − J H_B. -/
theorem layers [Nonempty ι] (A : Mat n) (B : Mat m) (hη : 0 < η)
    {i j : Doubled n} {i' j' : Doubled m} (J : ι → Cut n m)
    (hJ : ∀ l, Matches (J l) i j i' j')
    (P : ι → Finset (Doubled n)) (Q : ι → Finset (Doubled m))
    (hp : ∀ l k, l ≠ k → Disjoint (P l) (P k))
    (hq : ∀ l k, l ≠ k → Disjoint (Q l) (Q k))
    (hsupp : ∀ l x y, defect A B (J l) x y ≠ 0 → x ∈ P l ∧ y ∈ Q l)
    (K : ι → ℝ) (hK : ∀ l, 0 < K l)
    (hrow : ∀ l x, (∑ y, ‖defect A B (J l) x y‖) ≤ K l)
    (hcol : ∀ l y, (∑ x, ‖defect A B (J l) x y‖) ≤ K l) :
    ‖G A η i j - G B η i' j'‖ ≤ 1 / (η^2 * ∑ l, 1 / K l) := by
  have ha (l) := one_div_pos.mpr (hK l)
  apply weighted A B hη J hJ (fun l => 1 / K l) (fun l => (ha l).le)
    (Finset.sum_pos (fun l _ => ha l) Finset.univ_nonempty)
  · apply disjoint_charge P hp K hK _ hrow
    intro l x hx
    refine Finset.sum_eq_zero fun y _ => norm_eq_zero.mpr ?_
    exact Classical.byContradiction fun h => hx (hsupp l x y h).1
  · apply disjoint_charge Q hq K hK _ hcol
    intro l y hy
    refine Finset.sum_eq_zero fun x _ => norm_eq_zero.mpr ?_
    exact Classical.byContradiction fun h => hy (hsupp l x y h).2

end
end SpectralEdge.LocalGreen
