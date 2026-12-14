module

public import NeighborhoodShape

/-!
# Reading a labeled word tree as Bernoulli constraints

Every occupied edge joins a child slot to its parent. The tested set
is exactly the union of the internal rows and internal columns.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace

variable {n m : ℕ} {τ : Ω} {i : Fin n} {w : Word} {b : Bool}

def edge (a : Lab m τ i) (t : Slot m τ) :=
  arc (src t) (sign t) (label a (src t)) (label a (dst t))

def present (a : Lab m τ i) := Finset.univ.image (edge a)

def internal (a : Lab m τ i) := (ball τ m).image (label a)

def tested (a : Lab m τ i) : Finset (Fin n × Fin n) :=
  (internal a ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ internal a)

def absent (a : Lab m τ i) := tested a \ present a

theorem arc_reverse (u : Word) (b : Bool) (j : ℕ) (x y : Fin n) :
    arc (u ++ [(b,j)]) false y x = arc u b x y := by
  unfold arc
  rw [active_snoc]
  cases b <;> cases active u <;> rfl

private theorem arc_eq {u : Word} {c : Bool} {x y x' y' : Fin n}
    (h : arc u b x y = arc w c x' y') :
    x = x' ∧ y = y' ∨ x = y' ∧ y = x' := by
  unfold arc at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

private theorem arc_unique {c : Bool} {x y : Fin n} (hne : x ≠ y)
    (h : arc w b x y = arc w c x y) : b = c := by
  cases b <;> cases c <;> cases hw : active w <;> simp_all [arc]

private theorem edge_inj (a : Lab m τ i) : Function.Injective (edge a) := by
  intro t u h
  rcases arc_eq h with ⟨_,e⟩ | ⟨e,f⟩
  · exact dst_inj m τ (label_inj a (dst_mem t) (dst_mem u) e)
  · have e' := congrArg List.length (label_inj a (src_mem' t) (dst_mem u) e)
    have f' := congrArg List.length (label_inj a (dst_mem t) (src_mem' u) f)
    rw [dst_length] at e' f'
    omega

theorem present_card (a : Lab m τ i) :
    (present a).card = Fintype.card (Slot m τ) := by
  rw [present, Finset.card_image_of_injective _ (edge_inj a), Finset.card_univ]

theorem mem_tested (a : Lab m τ i) (x y : Fin n) :
    (x,y) ∈ tested a ↔ x ∈ internal a ∨ y ∈ internal a := by
  simp [tested]

theorem arc_tested (a : Lab m τ i) (hw : w ∈ ball τ m) (b : Bool) (x : Fin n) :
    arc w b (label a w) x ∈ tested a := by
  have h : label a w ∈ internal a := Finset.mem_image.mpr ⟨w,hw,rfl⟩
  unfold arc
  split <;> simp [mem_tested,h]

theorem present_sub (a : Lab m τ i) : present a ⊆ tested a := by
  intro e he
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he
  exact arc_tested a (src_mem t) _ _

theorem absent_card (a : Lab m τ i) :
    (absent a).card = 2*(ball τ m).card*n -
      ((ball τ m).card*(ball τ m).card+Fintype.card (Slot m τ)) := by
  have hi : (internal a).card = (ball τ m).card :=
    Finset.card_image_of_injOn ((label_inj a).mono (ball_mono τ (Nat.le_succ m)))
  let s := internal a
  have he : (s ×ˢ Finset.univ) ∩ (Finset.univ ×ˢ s) = s ×ˢ s := by
    ext x
    simp
  have h := Finset.card_union_add_card_inter (s ×ˢ Finset.univ) (Finset.univ ×ˢ s)
  rw [he, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, show s.card = _ from hi] at h
  have hh : (tested a).card + (ball τ m).card*(ball τ m).card = 2*(ball τ m).card*n :=
    h.trans (by ring)
  rw [absent, Finset.card_sdiff_of_subset (present_sub a), present_card, ← hh, ← Nat.sub_sub,
    Nat.add_sub_cancel]

private theorem edge_ne (a : Lab m τ i) (t : Slot m τ) :
    label a (src t) ≠ label a (dst t) := by
  intro e
  have he := congrArg List.length (label_inj a (src_mem' t) (dst_mem t) e)
  rw [dst_length] at he
  omega

theorem arc_present (a : Lab m τ i) (hw : w ∈ ball τ m) (b : Bool) (x : Fin n) :
    arc w b (label a w) x ∈ present a ↔ Parent (label a) w b x ∨
      ∃ j < τ (w,b), label a (w ++ [(b,j)]) = x := by
  have hw' := ball_mono τ (Nat.le_succ m) hw
  constructor
  · intro h
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp h
    rcases arc_eq e with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have hw₁ := label_inj a (src_mem' t) hw' hu
      subst w x
      have hb : sign t = b := arc_unique (edge_ne a t) e
      subst b
      exact Or.inr ⟨_,t.2.isLt,rfl⟩
    · have hw₁ := label_inj a (dst_mem t) hw' hv
      subst w x
      have hb : b = false := arc_unique (edge_ne a t).symm
        (e.symm.trans (arc_reverse (src t) (sign t) t.2.val _ _).symm)
      exact Or.inl ⟨hb,src t,_,rfl,rfl⟩
  · rintro (⟨rfl,u,⟨c,j⟩,rfl,rfl⟩ | ⟨j,hj,rfl⟩)
    · obtain ⟨hu,hj⟩ := mem_snoc.mp hw'
      exact Finset.mem_image.mpr ⟨slot hu hj,Finset.mem_univ _,(arc_reverse u c j _ _).symm⟩
    · exact Finset.mem_image.mpr ⟨slot hw hj,Finset.mem_univ _,rfl⟩

private theorem tested_arc (a : Lab m τ i) {e : Fin n × Fin n} (h : e ∈ tested a) :
    ∃ w ∈ ball τ m, ∃ b x, e = arc w b (label a w) x := by
  obtain ⟨x,y⟩ := e
  rcases (mem_tested a x y).mp h with hx | hy
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨u,hu,active u,y,by simp [arc]⟩
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨u,hu,!(active u),x,by simp [arc]⟩

theorem match_iff (a : Lab m τ i) (ω : Bernoulli.Ω n) :
    Match m i ω τ (label a) ↔ ω ∈ Pattern.constraints (present a) (absent a) := by
  constructor
  · intro h
    have he (e) (ht : e ∈ tested a) : ω e = true ↔ e ∈ present a := by
      obtain ⟨u,hu,c,x,rfl⟩ := tested_arc a ht
      rw [arc_present a hu, h.neighbors u hu]
    refine ⟨fun e hp => (he e (present_sub a hp)).mpr hp,?_⟩
    intro e hb
    obtain ⟨ht,hp⟩ := Finset.mem_sdiff.mp hb
    exact Bool.eq_false_iff.mpr (mt (he e ht).mp hp)
  · rintro ⟨ha,hb⟩
    refine ⟨label_root a,label_inj a,?_⟩
    intro u hu c x
    rw [← arc_present a hu]
    refine ⟨fun h => ?_,ha _⟩
    by_contra ht
    exact Bool.false_ne_true ((hb _ (Finset.mem_sdiff.mpr ⟨arc_tested a hu _ _,ht⟩)).symm.trans h)

end SpectralEdge.Neighborhood
end
