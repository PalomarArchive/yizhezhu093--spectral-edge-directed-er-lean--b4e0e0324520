module

public import PlantStream

/-! # Independence of the next two arrays from the previous blocks -/

@[expose] public section

namespace SpectralEdge.Plant
open MeasureTheory Finset Function Matrix SingularUpdate Bernoulli
noncomputable section

variable {n k u : ℕ} (σ : Equiv.Perm (Fin n)) (I A : Finset (Fin n)) (base : Ω n) (z : ℂ)

def stream (k : ℕ) (x : Grid n) := block σ k (ModelMoment.shifted z (merge I A base x))

theorem stream_old (h : k+1 ≤ n) (hu : u ≤ k) (x : Grid n) (y : Fin n → Bool) (a : Bool) :
    stream σ I A base z u (update x (embed σ (k+1) h 0,a) y) =
      stream σ I A base z u x := by
  ext i j
  have hi := embed_fresh σ h hu i
  have hj := embed_fresh σ h hu j
  simp only [stream,block_apply σ (show u ≤ n by omega),ModelMoment.shifted,
    Matrix.sub_apply,matrix,merge]
  rw [update_of_ne (show (embed σ u (by omega) i,false) ≠ (embed σ (k+1) h 0,a)
        from fun e => hi (congrArg Prod.fst e)),
      update_of_ne (show (embed σ u (by omega) j,true) ≠ (embed σ (k+1) h 0,a)
        from fun e => hj (congrArg Prod.fst e))]

theorem stream_column_old (h : k+1 ≤ n) (x : Grid n) (y : Fin n → Bool) :
    column (stream σ I A base z (k+1) (update x (embed σ (k+1) h 0,false) y)) =
      column (stream σ I A base z (k+1) x) := by
  funext i
  have hi := embed_fresh σ h (le_refl k) i
  simp only [column,stream,block_apply σ h,embed_succ,ModelMoment.shifted,
    Matrix.sub_apply,matrix,merge]
  rw [update_of_ne (show (embed σ k (by omega) i,false) ≠ (embed σ (k+1) h 0,false)
        from fun e => hi (congrArg Prod.fst e)),
      update_of_ne (show (embed σ (k+1) h 0,true) ≠ (embed σ (k+1) h 0,false) by simp)]

theorem stream_column (h : k+1 ≤ n) (hd : Disjoint I A)
    (hv : embed σ (k+1) h 0 ∈ A) (x : Grid n) :
    ∃ c : Vec k, ∀ y, column (stream σ I A base z (k+1)
      (update x (embed σ (k+1) h 0,true) y)) =
        SmallBall.fresh (embed σ k (by omega)) I c y := by
  let a := (embed σ (k+1) h 0,true)
  refine ⟨column (stream σ I A base z (k+1) (update x a (fun _ => false))),?_⟩
  intro y
  funext i
  have hn : embed σ (k+1) h 0 ∉ I := fun h' => disjoint_left.mp hd h' hv
  simp only [SmallBall.fresh,column,stream,block_apply σ h,embed_succ,ModelMoment.shifted,
    Matrix.sub_apply,matrix,merge,hn,hv,a,and_false,false_and,if_false,true_and,update_self]
  by_cases hg : embed σ k (by omega) i ∈ I
  · simp only [hg,if_true,true_and]
    split_ifs <;> first | contradiction | ring
  · simp [hg]

theorem stream_row (h : k+1 ≤ n) (hd : Disjoint I A)
    (hv : embed σ (k+1) h 0 ∈ A) (x : Grid n) :
    ∃ c : Vec (k+1), ∀ y, stream σ I A base z (k+1)
      (update x (embed σ (k+1) h 0,false) y) 0 =
        SmallBall.fresh (embed σ (k+1) h) I c y := by
  let a := (embed σ (k+1) h 0,false)
  refine ⟨stream σ I A base z (k+1) (update x a (fun _ => false)) 0,?_⟩
  intro y
  funext i
  have hn : embed σ (k+1) h 0 ∉ I := fun h' => disjoint_left.mp hd h' hv
  simp only [SmallBall.fresh,stream,block_apply σ h,ModelMoment.shifted,
    Matrix.sub_apply,matrix,merge,hn,hv,a,and_false,false_and,if_false,true_and,update_self]
  by_cases hg : embed σ (k+1) h i ∈ I
  · simp only [hg,if_true,true_and]
    split_ifs <;> first | contradiction | ring
  · simp [hg]

end
end SpectralEdge.Plant
