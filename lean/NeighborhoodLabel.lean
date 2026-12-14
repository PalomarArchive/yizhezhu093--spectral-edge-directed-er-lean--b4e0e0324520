module

public import NeighborhoodFormula

/-! # Counting injective labelings modulo the order of siblings -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace
open scoped Classical

variable {n m : ℕ} {τ : Ω} {i : Fin n}

abbrev Lab (m : ℕ) (τ : Ω) (i : Fin n) := Slot m τ ↪ {x : Fin n // x ≠ i}

def Ordered (a : Lab m τ i) : Prop :=
  ∀ j : Family m τ, StrictMono (fun t : Fin (size j) => a ⟨j,t⟩)

abbrev OrderedLab (m : ℕ) (τ : Ω) (i : Fin n) := {a : Lab m τ i // Ordered a}

abbrev Reordering (m : ℕ) (τ : Ω) := ∀ j : Family m τ, Equiv.Perm (Fin (size j))

def permute (a : Lab m τ i) (p : Reordering m τ) : Lab m τ i :=
  (Equiv.sigmaCongrRight p).toEmbedding.trans a

private theorem sort_one {α : Type} [LinearOrder α] (f : Fin n → α)
    (h : Function.Injective f) : ∃ p : Equiv.Perm (Fin n), StrictMono (f ∘ p) := by
  let e := Equiv.ofInjective f h
  letI : Fintype (Set.range f) := Fintype.ofEquiv _ e
  have hc : Fintype.card (Set.range f) = n :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  let g := Fintype.orderIsoFinOfCardEq (Set.range f) hc
  refine ⟨g.toEquiv.trans e.symm, ?_⟩
  have he : f ∘ (g.toEquiv.trans e.symm) = fun j => (g j).val := by
    funext j
    exact congrArg Subtype.val (e.apply_symm_apply (g j))
  rw [he]
  exact fun _ _ h' => g.strictMono h'

private theorem label_surjective (m : ℕ) (τ : Ω) (i : Fin n) :
    Function.Surjective (fun x : OrderedLab m τ i × Reordering m τ =>
      permute x.1.val x.2) := by
  intro a
  have h (j : Family m τ) := sort_one (fun t : Fin (size j) => a ⟨j,t⟩)
    (by intro s t e; simpa using a.injective e)
  choose p hp using h
  refine ⟨(⟨permute a p,fun j => hp j⟩,fun j => (p j).symm), ?_⟩
  apply Function.Embedding.ext
  rintro ⟨j,t⟩
  change a ⟨j,p j ((p j).symm t)⟩ = a ⟨j,t⟩
  rw [Equiv.apply_symm_apply]

private theorem same_range {α β : Type} (f : α → β) (p : Equiv.Perm α) :
    Set.range f = Set.range (fun j => f (p j)) := by
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨p.symm j, congrArg f (p.apply_symm_apply j)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,rfl⟩

private theorem label_injective (m : ℕ) (τ : Ω) (i : Fin n) :
    Function.Injective (fun x : OrderedLab m τ i × Reordering m τ =>
      permute x.1.val x.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ e
  have hp (j : Family m τ) (t : Fin (size j)) : a.val ⟨j,p j t⟩ = b.val ⟨j,q j t⟩ :=
    DFunLike.congr_fun e ⟨j,t⟩
  have he : a = b := by
    apply Subtype.ext
    apply Function.Embedding.ext
    rintro ⟨j,t⟩
    apply congrFun (_ : (fun t : Fin (size j) => a.val ⟨j,t⟩) = fun t => b.val ⟨j,t⟩) t
    rw [← (a.property j).range_inj (b.property j), same_range _ (p j), same_range
      (fun t => b.val ⟨j,t⟩) (q j)]
    exact congrArg Set.range (funext (hp j))
  subst b
  have hq : p = q := by
    funext j
    apply Equiv.ext
    intro t
    exact (a.property j).injective (hp j t)
  rw [hq]

theorem count_labels (m : ℕ) (τ : Ω) (i : Fin n) :
    Fintype.card (OrderedLab m τ i) * orders m τ =
      (n-1).descFactorial (Fintype.card (Slot m τ)) := by
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨label_injective m τ i, label_surjective m τ i⟩)
  have hc : Fintype.card {x : Fin n // x ≠ i} = n-1 := by
    simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun j : Fin n => j = i)
  have hr : Fintype.card (Reordering m τ) = orders m τ := by
    simp [Reordering, orders, Fintype.card_pi, Fintype.card_perm]
  rw [Fintype.card_prod, hr, Fintype.card_embedding_eq, hc] at h
  exact h

end SpectralEdge.Neighborhood
end
