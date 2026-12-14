module

public import Bernoulli
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
## Orthogonality of centered minors of the directed Bernoulli matrix

For a minor supported in S, all columns in S use independent centered
entries. One extra column outside S may be all ones. This is precisely
the type of minor appearing after a rank-one shift.
-/

@[expose] public section

namespace SpectralEdge.RandomCharpoly
open MeasureTheory Bernoulli Equiv Finset
noncomputable section

variable {n : ℕ}

def center (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

def walsh (d : ℝ) (A : Finset (Fin n × Fin n)) (ω : Ω n) : ℝ :=
  ∏ e ∈ A, center (prob d n) (ω e)

private theorem bit_int (d : ℝ) (n : ℕ) (f : Bool → ℝ) :
    (∫ x, f x ∂bit d n) = prob d n * f true + (1-prob d n) * f false := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, bit_true, bit_false, ENNReal.toReal_ofReal (prob_nonneg d n),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_le d n))]

/-- Square-free centered monomials in distinct sets of entries are orthogonal. -/
theorem orthogonal (d : ℝ) (A B : Finset (Fin n × Fin n)) :
    (∫ ω, walsh d A ω * walsh d B ω ∂law d n) =
      if A = B then (prob d n * (1-prob d n))^A.card else 0 := by
  let f (S : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (b : Bool) :=
    if e ∈ S then center (prob d n) b else 1
  have h (S : Finset (Fin n × Fin n)) (ω : Ω n) :
      walsh d S ω = ∏ e, f S e (ω e) := by
    rw [← prod_subset (subset_univ S) (f := fun e => f S e (ω e))
      (fun e _ he => if_neg he)]
    exact prod_congr rfl fun e he => (if_pos he).symm
  have hi : (∫ ω, walsh d A ω * walsh d B ω ∂law d n) =
      ∏ e, ∫ b, f A e b * f B e b ∂bit d n := by
    simp_rw [h, ← prod_mul_distrib]
    letI : MeasureSpace Bool := ⟨bit d n⟩
    letI : IsProbabilityMeasure (volume : Measure Bool) := bit_probability d n
    exact integral_fintype_prod_eq_prod
      (f := fun e b => f A e b * f B e b)
  rw [hi]
  split
  · next he =>
    subst B
    rw [← prod_subset (subset_univ A) (fun e _ he => by
      simp only [f,if_neg he,one_mul,integral_const,measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul]), ← prod_const]
    apply prod_congr rfl
    intro e he
    rw [bit_int]
    simp [f, he, center]
    ring
  · next he =>
    obtain ⟨e,hne⟩ := not_forall.mp (mt Finset.ext he)
    apply prod_eq_zero (mem_univ e)
    rw [bit_int]
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
      simp [f,ha,hb,center] at hne ⊢ <;> ring

def edges (S : Finset (Fin n)) (σ : Perm (Fin n)) :=
  S.image (fun j => (σ j,j))

theorem edges_card (S : Finset (Fin n)) (σ : Perm (Fin n)) :
    (edges S σ).card = S.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

theorem edges_snd (S : Finset (Fin n)) (σ : Perm (Fin n)) :
    (edges S σ).image Prod.snd = S := by
  simp [edges, image_image,Function.comp_def]

def supportedPerms (U : Finset (Fin n)) :=
  univ.filter (fun σ : Perm (Fin n) => σ.support ⊆ U)

theorem supported_count (U : Finset (Fin n)) :
    (supportedPerms U).card ≤ U.card.factorial := by
  let g (σ : ↥(supportedPerms U)) : Perm ↥U :=
    σ.val.subtypePerm (Perm.isInvariant_of_support_le (mem_filter.mp σ.property).2)
  have hg : Function.Injective g := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ U
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨i,hi⟩)
    · have he (ρ : ↥(supportedPerms U)) : ρ.val i = i :=
        Perm.notMem_support.mp fun hp => hi ((mem_filter.mp ρ.property).2 hp)
      rw [he σ, he τ]
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective g hg

theorem edges_unique {S U : Finset (Fin n)} (hu : (U \ S).card ≤ 1)
    {σ τ : Perm (Fin n)} (hσ : σ ∈ supportedPerms U)
    (hτ : τ ∈ supportedPerms U) (h : edges S σ = edges S τ) : σ = τ := by
  have hs : (τ⁻¹ * σ).support ⊆ U \ S := by
    intro j hj
    have hne : σ j ≠ τ j := by
      intro he
      apply Perm.mem_support.mp hj
      rw [Perm.mul_apply, he]
      simp
    apply mem_sdiff.mpr
    constructor
    · by_contra hn
      have hfix (ρ : Perm (Fin n)) (hr : ρ ∈ supportedPerms U) : ρ j = j :=
        Perm.notMem_support.mp fun hp => hn ((mem_filter.mp hr).2 hp)
      exact hne ((hfix σ hσ).trans (hfix τ hτ).symm)
    · intro hj'
      have hm : (σ j, j) ∈ edges S τ := h ▸ mem_image_of_mem _ hj'
      obtain ⟨i,_,he⟩ := mem_image.mp hm
      obtain ⟨h1,rfl⟩ := Prod.mk.inj he
      exact hne h1.symm
  exact (inv_mul_eq_one.mp (Perm.card_support_le_one.mp
    ((card_le_card hs).trans hu))).symm

/-- Extension of a centered principal minor on S to the columns U.
The columns in U \\ S are vectors of ones, and the columns outside
U are standard basis vectors. -/
def minor (d : ℝ) (S U : Finset (Fin n)) (ω : Ω n) : ℝ :=
  ∑ σ ∈ supportedPerms U, ((Perm.sign σ : ℤ) : ℝ) * walsh d (edges S σ) ω

theorem expect_mul_sum {ι κ : Type*} (d : ℝ) (s : Finset ι) (t : Finset κ)
    (a : ι → Ω n → ℝ) (b : κ → Ω n → ℝ) :
    (∫ ω, (∑ i ∈ s, a i ω) * (∑ j ∈ t, b j ω) ∂law d n) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ ω, a i ω * b j ω ∂law d n := by
  simp_rw [sum_mul, mul_sum, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

theorem expect_sq_sum {ι : Type*} (d : ℝ) (s : Finset ι) (a : ι → Ω n → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, a i ω * a j ω ∂law d n) = 0) :
    (∫ ω, (∑ i ∈ s, a i ω)^2 ∂law d n) =
      ∑ i ∈ s, ∫ ω, (a i ω)^2 ∂law d n := by
  simp only [sq]
  rw [expect_mul_sum d s s a a]
  exact sum_congr rfl fun i hi => sum_eq_single_of_mem i hi
    fun j hj hji => h i hi j hj hji.symm

theorem minor_ortho (d : ℝ) {S T : Finset (Fin n)} (hst : S ≠ T)
    (U V : Finset (Fin n)) :
    (∫ ω, minor d S U ω * minor d T V ω ∂law d n) = 0 := by
  unfold minor
  rw [expect_mul_sum d _ _ (fun σ ω => ((Perm.sign σ : ℤ) : ℝ) * walsh d (edges S σ) ω)
    (fun τ ω => ((Perm.sign τ : ℤ) : ℝ) * walsh d (edges T τ) ω)]
  refine sum_eq_zero fun σ _ => sum_eq_zero fun τ _ => ?_
  have hne : edges S σ ≠ edges T τ := by
    intro h
    exact hst (by rw [← edges_snd S σ, h, edges_snd])
  simp_rw [mul_mul_mul_comm (((Perm.sign σ : ℤ) : ℝ)) _
    (((Perm.sign τ : ℤ) : ℝ)), integral_const_mul, orthogonal, if_neg hne, mul_zero]

theorem minor_sq (d : ℝ) {S U : Finset (Fin n)} (hu : (U \ S).card ≤ 1) :
    (∫ ω, (minor d S U ω)^2 ∂law d n) ≤ (U.card.factorial : ℝ) * (prob d n)^S.card := by
  unfold minor
  rw [expect_sq_sum d _ (fun σ ω => ((Perm.sign σ : ℤ) : ℝ) * walsh d (edges S σ) ω)]
  · apply le_trans (b := ∑ _σ ∈ supportedPerms U, (prob d n)^S.card)
    · refine sum_le_sum fun σ _ => ?_
      simp only [mul_pow, integral_const_mul]
      simp only [sq, orthogonal, if_true, edges_card]
      have he : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      rw [he, one_mul]
      exact pow_le_pow_left₀ (mul_nonneg (prob_nonneg d n) (sub_nonneg.mpr (prob_le d n)))
        (mul_le_of_le_one_right (prob_nonneg d n) (sub_le_self _ (prob_nonneg d n))) _
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (supported_count U))
        (pow_nonneg (prob_nonneg d n) _)
  · intro σ hσ τ hτ hne
    have h : edges S σ ≠ edges S τ := fun he => hne (edges_unique hu hσ hτ he)
    simp_rw [mul_mul_mul_comm (((Perm.sign σ : ℤ) : ℝ)) _
      (((Perm.sign τ : ℤ) : ℝ)), integral_const_mul, orthogonal, if_neg h, mul_zero]

theorem minor_eq (d : ℝ) {S U : Finset (Fin n)} (hs : S ⊆ U) (ω : Ω n) :
    minor d S U ω = Matrix.det (fun i j => if j ∈ S then center (prob d n) (ω (i,j))
      else if j ∈ U then 1 else if i = j then 1 else 0 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [minor, supportedPerms, Matrix.det_apply' (M := (fun i j => if j ∈ S then center (prob d n) (ω (i,j))
      else if j ∈ U then 1 else if i = j then 1 else 0 : Matrix (Fin n) (Fin n) ℝ)), sum_filter]
  apply sum_congr rfl
  intro σ _
  split
  · next he =>
    unfold walsh edges
    rw [prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    congr 1
    rw [← prod_subset (subset_univ S) (f := fun j =>
      if j ∈ S then center (prob d n) (ω (σ j,j))
      else if j ∈ U then (1:ℝ) else if σ j = j then 1 else 0) (by
        intro j _ hj
        simp only [if_neg hj]
        split
        · rfl
        · next hu => exact if_pos (Perm.notMem_support.mp fun hp => hu (he hp)))]
    exact prod_congr rfl fun j hj => (if_pos hj).symm
  · next he =>
    obtain ⟨j,hj,hu⟩ := Finset.not_subset.mp he
    have hv : j ∉ S := fun h => hu (hs h)
    symm
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ j) (by simp [hv,hu,Perm.mem_support.mp hj])

theorem minor_zero (d : ℝ) {S U : Finset (Fin n)} (hs : S ⊆ U)
    (h : 1 < (U \ S).card) (ω : Ω n) : minor d S U ω = 0 := by
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp h
  rw [minor_eq d hs]
  apply Matrix.det_zero_of_column_eq hij
  intro k
  simp [(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2]

end
end SpectralEdge.RandomCharpoly
