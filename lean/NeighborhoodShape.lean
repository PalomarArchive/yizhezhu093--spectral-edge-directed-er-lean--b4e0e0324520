module

public import NeighborhoodLabel

/-! # Passing between child slots and words -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace
open scoped Classical

variable {n m : ℕ} {τ : Ω} {i : Fin n} {w : Word} {b : Bool} {j : ℕ}

def src (t : Slot m τ) : Word := t.1.val.1
def sign (t : Slot m τ) : Bool := t.1.val.2
def dst (t : Slot m τ) : Word := src t ++ [(sign t,t.2.val)]

def slot (hw : w ∈ ball τ m) (hj : j < τ (w,b)) : Slot m τ :=
  ⟨⟨(w,b), Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩⟩,⟨j,hj⟩⟩

theorem src_mem (t : Slot m τ) : src t ∈ ball τ m := (Finset.mem_product.mp t.1.property).1

theorem dst_mem (t : Slot m τ) : dst t ∈ ball τ (m+1) :=
  mem_snoc.mpr ⟨src_mem t,t.2.isLt⟩

theorem src_mem' (t : Slot m τ) : src t ∈ ball τ (m+1) :=
  ball_mono τ (Nat.le_succ m) (src_mem t)

theorem dst_ne_nil (t : Slot m τ) : dst t ≠ [] := by simp [dst]

theorem dst_length (t : Slot m τ) : (dst t).length = (src t).length + 1 := by simp [dst]

theorem dst_inj (m : ℕ) (τ : Ω) : Function.Injective (dst (m := m) (τ := τ)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  obtain ⟨hu,hv⟩ := snoc_eq.mp h
  obtain ⟨ht,he⟩ := Prod.mk.inj hv
  have e : a = b := Subtype.ext (Prod.ext hu ht)
  subst b
  exact congrArg (fun i : Fin (size a) => (⟨a,i⟩ : Slot m τ)) (Fin.ext he)

theorem word_cases (hw : w ∈ ball τ (m+1)) :
    w = [] ∨ ∃ t : Slot m τ, w = dst t := by
  refine List.reverseRecOn (motive := fun w => w ∈ ball τ (m+1) →
    w = [] ∨ ∃ t : Slot m τ, w = dst t) w (fun _ => Or.inl rfl) ?_ hw
  rintro u ⟨b,j⟩ _ hu
  exact Or.inr ⟨slot (mem_snoc.mp hu).1 (mem_snoc.mp hu).2,rfl⟩

def label (a : Lab m τ i) (w : Word) : Fin n :=
  if w = [] then i else Function.extend dst (fun t => (a t).val) (fun _ => i) w

@[simp] theorem label_root (a : Lab m τ i) : label a [] = i := if_pos rfl

@[simp] theorem label_dst (a : Lab m τ i) (t : Slot m τ) : label a (dst t) = (a t).val := by
  rw [label, if_neg (dst_ne_nil _), (dst_inj m τ).extend_apply]

theorem label_inj (a : Lab m τ i) : Set.InjOn (label a) ↑(ball τ (m+1)) := by
  intro u hu v hv huv
  rcases word_cases hu with rfl | ⟨s,rfl⟩ <;> rcases word_cases hv with rfl | ⟨t,rfl⟩
  · rfl
  · rw [label_root, label_dst] at huv
    exact ((a t).property huv.symm).elim
  · rw [label_dst, label_root] at huv
    exact ((a s).property huv).elim
  · rw [label_dst, label_dst] at huv
    exact congrArg dst (a.injective (Subtype.ext huv))

theorem label_sorted (a : OrderedLab m τ i) : Sorted m τ (label a.val) := by
  intro w hw b j k h
  change label a.val (dst (slot hw j.isLt)) < label a.val (dst (slot hw k.isLt))
  rw [label_dst,label_dst]
  let q : Family m τ := ⟨(w,b),Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩⟩
  exact a.property q (show (j : Fin (size q)) < k from h)

theorem reconstruct {ω : Bernoulli.Ω n} {ℓ : Word → Fin n}
    (e : Match m i ω τ ℓ) (s : Sorted m τ ℓ) :
    ∃ a : OrderedLab m τ i, Match m i ω τ (label a.val) := by
  let a : Lab m τ i := {
    toFun t := ⟨ℓ (dst t),fun h => dst_ne_nil t
      (e.inj (dst_mem t) (nil_mem τ (m+1)) (h.trans e.root.symm))⟩
    inj' := fun t u h => dst_inj m τ (e.inj (dst_mem t) (dst_mem u)
      (congrArg Subtype.val h)) }
  have ha : Ordered a := by
    intro j x y h
    exact s j.val.1 (Finset.mem_product.mp j.property).1 j.val.2 h
  have he : ∀ w ∈ ball τ (m+1), label a w = ℓ w := by
    intro v hv
    rcases word_cases hv with rfl | ⟨t,rfl⟩
    · rw [label_root, e.root]
    · exact label_dst a t
  refine ⟨⟨a,ha⟩,label_root a,label_inj a,?_⟩
  intro v hv c x
  change ω (arc v c (label a v) x) = true ↔ Parent (label a) v c x ∨ _
  rw [he v (ball_mono τ (Nat.le_succ m) hv), e.neighbors v hv]
  refine or_congr (and_congr_right fun _ => ?_) ?_
  · exact exists_congr fun u => exists_congr fun z => and_congr_right fun eu => by
      rw [he u (parent_mem (a := z) (ball_mono τ (Nat.le_succ m) (eu ▸ hv)))]
  · exact exists_congr fun l => and_congr_right fun hl => by
      change ℓ (v ++ [(c,l)]) = x ↔ label a (v ++ [(c,l)]) = x
      rw [he _ (mem_snoc.mpr ⟨hv,hl⟩)]

end SpectralEdge.Neighborhood
end
