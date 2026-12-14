module

public import SmallProjection
public import PlantDefs
public import SVTests

/-! # A nested stream of principal submatrices -/

@[expose] public section

namespace SpectralEdge.Plant
open MeasureTheory Finset Matrix SingularUpdate Bernoulli
noncomputable section

variable {m n r k : ℕ}

/-- A linear number of large columns above a fixed core. -/
def SpreadProjection (M : Mat r m) (ℓ : ℕ) (e : Fin m ↪ Fin n)
    (I : Finset (Fin n)) (κ b : ℝ) : Prop :=
  ∃ J : Finset (Fin m), κ*n ≤ (J.card : ℝ) ∧ (∀ i ∈ J, e i ∈ I) ∧
    (∀ i ∈ J, b^2 ≤ energy (projection M ℓ i))

def spreadCol (M : Mat m m) (j : ℕ) (e : Fin m ↪ Fin n)
    (I : Finset (Fin n)) (κ b : ℝ) : Prop :=
  colNeeded M j ((b/1000)^2) → SpreadProjection Mᴴ (m - directions j) e I κ b

def spreadRow (M : Mat m m) (Y : Vec m) (j : ℕ) (e : Fin (m+1) ↪ Fin n)
    (I : Finset (Fin n)) (κ b : ℝ) : Prop :=
  rowNeeded M j ((b/1000)^2) → SpreadProjection (addCol M Y) (m+1 - directions j) e I κ b

/-- We insert the new vertex at the front, exposing the last k indices
in permutation order. -/
def embed (σ : Equiv.Perm (Fin n)) (k : ℕ) (h : k ≤ n) : Fin k ↪ Fin n where
  toFun i := σ ⟨n-k+i.val,by omega⟩
  inj' := by
    intro i j hij
    have he := congrArg Fin.val (σ.injective hij)
    exact Fin.ext (Nat.add_left_cancel he)

theorem embed_apply (σ : Equiv.Perm (Fin n)) (h : k ≤ n) (i : Fin k) :
    embed σ k h i = σ ⟨n-k+i.val,by omega⟩ := rfl

theorem embed_full (σ : Equiv.Perm (Fin n)) (i : Fin n) : embed σ n le_rfl i = σ i := by
  rw [embed_apply]
  congr 1
  ext
  simp

theorem embed_succ (σ : Equiv.Perm (Fin n)) (h : k+1 ≤ n) (i : Fin k) :
    embed σ (k+1) h i.succ = embed σ k (by omega) i := by
  rw [embed_apply,embed_apply]
  apply congrArg σ
  ext
  simp only [Fin.val_succ]
  omega

theorem embed_fresh (σ : Equiv.Perm (Fin n)) (h : k+1 ≤ n) {u : ℕ}
    (hu : u ≤ k) (i : Fin u) : embed σ u (by omega) i ≠ embed σ (k+1) h 0 := by
  intro he
  have he' := congrArg Fin.val (σ.injective he)
  change n-u+i.val = n-(k+1)+0 at he'
  omega

def block (σ : Equiv.Perm (Fin n)) (k : ℕ) (M : Mat n n) : Mat k k :=
  if h : k ≤ n then M.submatrix (embed σ k h) (embed σ k h) else 0

theorem block_apply (σ : Equiv.Perm (Fin n)) (h : k ≤ n) (M : Mat n n) (i j : Fin k) :
    block σ k M i j = M (embed σ k h i) (embed σ k h j) := by simp [block,h]

theorem block_succ (σ : Equiv.Perm (Fin n)) (h : k+1 ≤ n) (M : Mat n n) :
    (block σ (k+1) M).submatrix Fin.succ Fin.succ = block σ k M := by
  ext i j
  simp only [submatrix_apply,block_apply σ h,block_apply σ (show k ≤ n by omega),embed_succ]

theorem block_full (σ : Equiv.Perm (Fin n)) (M : Mat n n) :
    block σ n M = M.submatrix σ σ := by
  ext i j
  rw [block_apply σ le_rfl,embed_full,embed_full,submatrix_apply]

end
end SpectralEdge.Plant
