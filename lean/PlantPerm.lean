module

public import PlantDefs

/-! # Ordering heavy and successfully planted vertices -/

@[expose] public section

namespace SpectralEdge.Plant
open Finset
noncomputable section

variable {n H N : ℕ} {T V : Finset (Fin n)} {tag : Tag n}

theorem permutation (hT : T.card = H) (hN : N ≤ (accepted V tag).card)
    (hdis : Disjoint V T) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, i.val < H → σ i ∈ T) ∧
      (∀ i : Fin n, H ≤ i.val → i.val < H+N → σ i ∈ accepted V tag) ∧
      (∀ i : Fin n, H ≤ i.val → σ i ∉ T) := by
  classical
  subst H
  let A := accepted V tag
  let a : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let b : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hd (x : ↥A) (y : ↥T) : (x:Fin n) ≠ y := fun he =>
    disjoint_left.mp hdis (filter_subset _ V x.2) (he.symm ▸ y.2)
  let I := {i : Fin n // i.val < T.card+N}
  let f (i : I) : Fin n := if hi : i.val.val < T.card then
    a ⟨i.val.val,hi⟩ else b ⟨i.val.val - T.card,by
      have hu := i.2
      change N ≤ A.card at hN
      omega⟩
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    split at h <;> split at h
    · have he := a.injective (Subtype.ext h)
      exact Subtype.ext (Fin.ext (congrArg (@Fin.val T.card) he))
    · exact (hd _ _ h.symm).elim
    · exact (hd _ _ h).elim
    · have he := congrArg Fin.val (b.injective (Subtype.ext h))
      apply Subtype.ext
      apply Fin.ext
      dsimp at he
      omega
  let e := Equiv.ofInjective f hf
  let σ := e.extendSubtype
  have hσ (i : Fin n) (hi : i.val < T.card+N) : σ i = f ⟨i,hi⟩ :=
    e.extendSubtype_apply_of_mem i hi
  refine ⟨σ,?_,?_,?_⟩
  · intro i hi
    rw [hσ i (by omega)]
    simp only [f,dif_pos hi]
    exact Subtype.property _
  · intro i hi hu
    rw [hσ i hu]
    simp only [f,dif_neg (not_lt.mpr hi)]
    exact Subtype.property _
  · intro i hi h
    let j := a.symm ⟨σ i,h⟩
    have ht : T.card ≤ n := by simpa using T.card_le_univ
    let k : Fin n := ⟨j.val,j.isLt.trans_le ht⟩
    have hk : k.val < T.card := j.isLt
    have he : σ k = σ i := by
      rw [hσ k (by omega)]
      simp only [f,dif_pos hk]
      exact congrArg Subtype.val (a.apply_symm_apply ⟨σ i,h⟩)
    exact (not_lt.mpr hi) ((σ.injective he) ▸ hk)

end
end SpectralEdge.Plant
