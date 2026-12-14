module

public import TreeSpace
public import Pattern

/-!
# Directed neighborhoods

A word records successive child indices, beginning at the root. A child
on the first side flips the active end of the new pair, while a child
on the other side preserves it. The edge to the parent therefore always
lies on the first side. We expose all edges incident to the internal
ball; edges joining two boundary vertices are not tested.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace

abbrev Word := List Letter

def active (w : Word) : Bool :=
  w.foldl (fun z a => if a.1 then z else !z) false

@[simp] theorem active_nil : active [] = false := rfl

theorem active_snoc (w : Word) (a : Letter) :
    active (w ++ [a]) = if a.1 then active w else !(active w) := by
  simp [active, List.foldl_append]

def ball (τ : Ω) : ℕ → Finset Word
  | 0 => {[]}
  | m+1 => insert [] ((ball τ m).biUnion fun w =>
      Finset.univ.biUnion fun b : Bool =>
        (Finset.range (τ (w,b))).image fun j => w ++ [(b,j)])

@[simp] theorem nil_mem (τ : Ω) (m : ℕ) : [] ∈ ball τ m := by
  cases m <;> simp [ball]

theorem snoc_eq {w v : Word} {a b : Letter} :
    w ++ [a] = v ++ [b] ↔ w = v ∧ a = b := by
  constructor
  · intro h
    have e := congrArg List.reverse h
    simpa [and_comm] using e
  rintro ⟨rfl,rfl⟩
  rfl

@[simp] theorem mem_snoc {τ : Ω} {m : ℕ} {w : Word} {b : Bool} {j : ℕ} :
    w ++ [(b,j)] ∈ ball τ (m+1) ↔ w ∈ ball τ m ∧ j < τ (w,b) := by
  simp [ball, snoc_eq]
  constructor
  · rintro ⟨u,hu,(⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩)⟩ <;> exact ⟨hu,h⟩
  · rintro ⟨hu,h⟩
    exact ⟨w,hu, by cases b <;> simp [h]⟩

theorem ball_mono (τ : Ω) : Monotone (ball τ) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m with
  | zero => simp [ball]
  | succ m ih =>
    intro w hw
    refine List.reverseRecOn (motive := fun v => v ∈ ball τ (m+1) → v ∈ ball τ (m+2))
      w (fun _ => nil_mem _ _) ?_ hw
    rintro u ⟨b,j⟩ _ hu
    exact mem_snoc.mpr ⟨ih (mem_snoc.mp hu).1, (mem_snoc.mp hu).2⟩

theorem parent_mem {τ : Ω} {m : ℕ} {w : Word} {a : Letter}
    (h : w ++ [a] ∈ ball τ m) : w ∈ ball τ m :=
  (mem_snoc.mp (ball_mono τ (Nat.le_succ m) h)).1

variable {n : ℕ}

def arc (w : Word) (b : Bool) (x y : Fin n) : Fin n × Fin n :=
  if b = active w then (x,y) else (y,x)

def Parent (ℓ : Word → Fin n) (w : Word) (b : Bool) (x : Fin n) : Prop :=
  b = false ∧ ∃ u a, w = u ++ [a] ∧ ℓ u = x

structure Match (m : ℕ) (i : Fin n) (ω : Bernoulli.Ω n) (τ : Ω)
    (ℓ : Word → Fin n) : Prop where
  root : ℓ [] = i
  inj : Set.InjOn ℓ ↑(ball τ (m+1))
  neighbors : ∀ w ∈ ball τ m, ∀ b x,
    ω (arc w b (ℓ w) x) = true ↔ Parent ℓ w b x ∨ ∃ j < τ (w,b), ℓ (w ++ [(b,j)]) = x

def Sorted (m : ℕ) (τ : Ω) (ℓ : Word → Fin n) : Prop :=
  ∀ w ∈ ball τ m, ∀ b, StrictMono (fun j : Fin (τ (w,b)) => ℓ (w ++ [(b,j.val)]))

def finiteEvent (m : ℕ) (i : Fin n) (τ : Ω) : Set (Bernoulli.Ω n) :=
  {ω | ∃ ℓ, Match m i ω τ ℓ ∧ Sorted m τ ℓ}

def cylinder (m : ℕ) (τ : Ω) : Set Ω :=
  {σ | ∀ w ∈ ball τ m, ∀ b, σ (w,b) = τ (w,b)}

end SpectralEdge.Neighborhood
end
