module

public import PlantPerm
public import PlantStream
public import ProjectedRows

/-! # Fitting the exposure order to the core and the heavy set -/

@[expose] public section

namespace SpectralEdge.Plant
open Finset
noncomputable section

variable {m n N H : ℕ} {T V I : Finset (Fin n)} {tag : Tag n}

theorem schedule (hT : T.card = H) (hN : N ≤ (accepted V tag).card)
    (hdis : Disjoint V T) (hI : Disjoint I (V ∪ T)) (hn : m+(N+H)=n) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, i.val < H → σ i ∈ T) ∧
      (∀ i : Fin n, H ≤ i.val → i.val < H+N → σ i ∈ accepted V tag) ∧
      (∀ i : Fin n, H ≤ i.val → σ i ∉ T) ∧
      (∀ k, m ≤ k → ∀ hk : k ≤ n, I ⊆ Spread.inds (embed σ k hk)) ∧
      (∀ t, N ≤ t → ∀ ht : m+t+1 ≤ n, embed σ (m+t+1) ht 0 ∈ T) := by
  obtain ⟨σ,hs,ha,ho⟩ := permutation hT hN hdis
  refine ⟨σ,hs,ha,ho,?_,?_⟩
  · intro k hk hk' i hi
    let j := σ.symm i
    have he : σ j = i := σ.apply_symm_apply i
    have hj : H+N ≤ j.val := by
      by_contra! h
      apply disjoint_left.mp hI hi
      rw [← he]
      by_cases hl : j.val < H
      · exact mem_union_right _ (hs j hl)
      exact mem_union_left _ (mem_filter.mp (ha j (by omega) h)).1
    let a : Fin k := ⟨j.val - (n-k),by omega⟩
    have hjs : embed σ k hk' a = σ j := by
      rw [embed_apply]
      apply congrArg σ
      ext
      change n-k+(j.val-(n-k)) = j.val
      omega
    exact mem_map.mpr ⟨a,mem_univ _,hjs.trans he⟩
  · intro t ht htn
    rw [embed_apply]
    exact hs _ (by simp only [Fin.val_zero]; omega)

end
end SpectralEdge.Plant
