module

public import Star
public import LocalCompare

@[expose] public section

noncomputable section
namespace SpectralEdge.Star
open Real Finset Transport LocalCompare

variable {η r U V : ℝ} {n : ℕ} {Y : ℕ → ℝ}

theorem chosen_lt (he : 0 < η) (hp : ∀ i, 0 < Y i)
    (hs : U = η + ∑ i ∈ range n, Y i) (i : ℕ) (hi : i < n) : Y i < U := by
  rw [hs]
  exact lt_of_le_of_lt (single_le_sum (f := Y) (fun k _ => (hp k).le) (mem_range.mpr hi))
    (lt_add_of_pos_left _ he)

def weights (n : ℕ) (η r U V : ℝ) (Y : ℕ → ℝ) : Option (Fin (n+1)) → ℝ
  | none => η * msg r U V
  | some i => Fin.cases (motive := fun _ => ℝ) (pair r U V)
    (fun j => msg r U V * Y j.val) i

def neighbor (n : ℕ) (r U V : ℝ) (Y : ℕ → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (motive := fun _ => ℝ) (msg r V U) (fun j => far r U V (Y j.val))

def assignment (he : 0 < η) (hr : 0 < r) (hU : 0 < U) (hV : 0 < V)
    (hp : ∀ i, 0 < Y i) (hs : U = η + ∑ i ∈ range n, Y i) :
    Optimal n η r where
  x := weights n η r U V Y
  X := msg r U V
  Y := neighbor n r U V Y
  Xp := msg_pos hr hU hV
  xp := by
    rintro (_|i)
    · exact mul_pos he (msg_pos hr hU hV)
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact pair_pos hr hU hV
      · exact mul_pos (msg_pos hr hU hV) (hp j.val)
  xl := by
    have hu : η ≤ U := by
      rw [hs]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (hp i).le))
    rintro (_|i)
    · change η * msg r U V < 1
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hu (msg_pos hr hU hV).le).trans_lt (msg_lt hr hU hV)
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact pair_lt hr hU hV
      · exact (mul_lt_mul_of_pos_left (chosen_lt he hp hs j.val j.isLt)
          (msg_pos hr hU hV)).trans (msg_lt hr hU hV)
  xs := by
    rw [Fintype.sum_option, Fin.sum_univ_succ]
    change η * msg r U V + (pair r U V + ∑ i : Fin n, msg r U V * Y i.val) = 1
    rw [← mul_sum, Fin.sum_univ_eq_sum_range]
    have ha := congrArg (fun x => msg r U V * x) hs
    linarith only [ha, sum_rule hr hU hV]
  Yp := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact msg_pos hr hV hU
    · refine mul_pos (hp j.val) (sub_pos.mpr ?_)
      exact (mul_lt_mul_of_pos_left (chosen_lt he hp hs j.val j.isLt)
        (msg_pos hr hU hV)).trans (msg_lt hr hU hV)
  occupancy := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [weights, neighbor] using pair_rule hr hU hV
    · simp only [weights, neighbor, Fin.cases_succ, Fin.succ_ne_zero, if_false, far]
      ring
  unused := rfl

end SpectralEdge.Star
end
