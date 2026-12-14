module

public import TraceTheorem

/-! ## Pruning an ordered neighborhood

To pass to an induced subgraph, retain only the children still present
and enumerate them again from zero, separately on each side. The
embedding into the original tree preserves depths and active ends.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Prune
open TreeSpace Neighborhood Finset

abbrev Kept := Word → Bool → Finset ℕ

def number (S : Finset ℕ) (i : ℕ) :=
  if h : i < S.card then (S.equivFin.symm ⟨i,h⟩).val else 0

theorem number_mem {S : Finset ℕ} {i : ℕ} (h : i < S.card) : number S i ∈ S := by
  rw [number,dif_pos h]
  exact Subtype.property _

theorem number_surj {S : Finset ℕ} {j : ℕ} (h : j ∈ S) :
    ∃ i < S.card, number S i = j := by
  let k := S.equivFin ⟨j,h⟩
  exact ⟨k,k.isLt,by rw [number,dif_pos k.isLt]; simp [k]⟩

theorem number_inj {S : Finset ℕ} {i j : ℕ} (hi : i < S.card) (hj : j < S.card)
    (he : number S i = number S j) : i = j := by
  rw [number,dif_pos hi,number,dif_pos hj] at he
  exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))

def encode (K : Kept) (w : Word) : Word :=
  w.foldl (fun v a => v ++ [(a.1,number (K v a.1) a.2)]) []

@[simp] theorem encode_nil (K : Kept) : encode K [] = [] := rfl

@[simp] theorem encode_snoc (K : Kept) (w : Word) (b : Bool) (i : ℕ) :
    encode K (w ++ [(b,i)]) = encode K w ++ [(b,number (K (encode K w) b) i)] := by
  simp [encode,List.foldl_append]

@[simp] theorem active_encode (K : Kept) (w : Word) :
    active (encode K w) = active w := by
  refine List.reverseRecOn (motive := fun v => active (encode K v) = active v) w rfl ?_
  rintro u ⟨b,j⟩ ih
  simp only [encode_snoc,active_snoc,ih]

def reduced (K : Kept) : Ω := fun p => (K (encode K p.1) p.2).card

theorem encode_inj (K : Kept) (k : ℕ) : Set.InjOn (encode K) ↑(ball (reduced K) k) := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    intro w hw v hv he
    change w ∈ ball (reduced K) (k+1) at hw
    change v ∈ ball (reduced K) (k+1) at hv
    refine List.reverseRecOn (motive := fun u =>
      u ∈ ball (reduced K) (k+1) → encode K u = encode K v → u = v) w ?_ ?_ hw he
    · intro _ h
      refine List.reverseRecOn (motive := fun u => encode K [] = encode K u → [] = u)
        v (fun _ => rfl) ?_ h
      rintro t ⟨b,j⟩ _ h'
      simp at h'
    rintro u ⟨b,i⟩ _ hu heq
    refine List.reverseRecOn (motive := fun t =>
      t ∈ ball (reduced K) (k+1) → encode K (u ++ [(b,i)]) = encode K t →
      u ++ [(b,i)] = t) v ?_ ?_ hv heq
    · simp
    rintro t ⟨c,j⟩ _ ht he
    obtain ⟨hu',hi⟩ := mem_snoc.mp hu
    obtain ⟨ht',hj⟩ := mem_snoc.mp ht
    rw [encode_snoc,encode_snoc,snoc_eq,Prod.mk.injEq] at he
    obtain ⟨ha,rfl,hb⟩ := he
    obtain rfl := ih hu' ht' ha
    rw [number_inj hi hj hb]

variable {n m k : ℕ} {e : Fin m ↪ Fin n} {τ : Ω} {ℓ : Word → Fin n}

open Classical in
def retain (e : Fin m ↪ Fin n) (τ : Ω) (ℓ : Word → Fin n) : Kept :=
  fun w b => (range (τ (w,b))).filter (fun j => ℓ (w ++ [(b,j)]) ∈ Set.range e)

theorem retained {u : Word} {b : Bool} {i : ℕ} :
    i ∈ retain e τ ℓ u b ↔ i < τ (u,b) ∧ ℓ (u ++ [(b,i)]) ∈ Set.range e := by
  classical
  simp [retain]

theorem encode_mem (e : Fin m ↪ Fin n) (τ : Ω) (ℓ : Word → Fin n) {w : Word}
    (hw : w ∈ ball (reduced (retain e τ ℓ)) k) : encode (retain e τ ℓ) w ∈ ball τ k := by
  let K := retain e τ ℓ
  induction k generalizing w with
  | zero => simp [ball] at hw; simp [hw]
  | succ k ih =>
    refine List.reverseRecOn (motive := fun u =>
      u ∈ ball (reduced K) (k+1) → encode K u ∈ ball τ (k+1)) w (by simp) ?_ hw
    rintro v ⟨b,j⟩ _ hv
    obtain ⟨hv,hj⟩ := mem_snoc.mp hv
    rw [encode_snoc,mem_snoc]
    exact ⟨ih hv,(retained.mp (number_mem hj)).1⟩

theorem encode_range (h0 : ℓ [] ∈ Set.range e) {w : Word}
    (hw : w ∈ ball (reduced (retain e τ ℓ)) k) :
    ℓ (encode (retain e τ ℓ) w) ∈ Set.range e := by
  let K := retain e τ ℓ
  refine List.reverseRecOn (motive := fun u => u ∈ ball (reduced K) k →
    ℓ (encode K u) ∈ Set.range e) w (fun _ => h0) ?_ hw
  rintro v ⟨b,j⟩ _ hv
  have hj := (mem_snoc.mp (ball_mono (reduced K) (Nat.le_succ k) hv)).2
  rw [encode_snoc]
  exact (retained.mp (number_mem hj)).2

end SpectralEdge.Prune
end
