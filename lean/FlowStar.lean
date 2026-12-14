module

public import Assignment

/-!
## Expressing the endpoint variation through deleted-edge messages

The two radii may have different incident messages but use the same
edge labels. After removal of one ordinary edge, only the near message
and the corresponding mark remain in its flux term.
-/

@[expose] public section

namespace SpectralEdge.Star
open Real Finset Transport LocalCompare
noncomputable section

variable {η r u U V S T t : ℝ} {n : ℕ} {Y Z : ℕ → ℝ}
variable (he : 0 < η) (hr : 0 < r) (hU : 0 < U) (hV : 0 < V)
    (hp : ∀ i, 0 < Y i) (hs : U = η + ∑ i ∈ range n, Y i)
    (hu : 0 < u) (hS : 0 < S) (hT : 0 < T)
    (hq : ∀ i, 0 < Z i) (hs' : S = η + ∑ i ∈ range n, Z i)

/-- The competitor c is described by its edge coordinates. Its unused
coordinate does not enter the flux. -/
theorem flux_eq (c : Feasible n)
    (c_pair : c.x (some 0) = (1-t) * (assignment he hu hS hT hq hs').x (some 0) + t)
    (c_ord : ∀ i : Fin n, c.x (some i.succ) =
      (1-t) * (assignment he hu hS hT hq hs').x (some i.succ)) :
    (assignment he hr hU hV hp hs).flux c =
      flow V U ((1-t)*pair u S T + t - pair r U V) +
      ∑ i ∈ range n, flow (near r U V (Y i)) (Y i)
        ((1-t)*occ (near u S T (Z i)) (Z i) - occ (near r U V (Y i)) (Y i)) := by
  rw [Optimal.flux, Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · rw [c_pair]
    exact pair_flow hr hU hV
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [c_ord i]
    change flow (msg r U V) (far r U V (Y i.val))
      ((1-t)*(msg u S T * Z i.val) - msg r U V * Y i.val) = _
    have hy := chosen_lt he hp hs i.val i.isLt
    have hz := chosen_lt he hq hs' i.val i.isLt
    rw [flow_reduce hr hV (hp _) hy, (restore hr hV (hp _) hy).2.2,
      (restore hu hT (hq _) hz).2.2]

/-- Direct change to the second assignment. -/
theorem flux_direct :
    (assignment he hr hU hV hp hs).flux (assignment he hu hS hT hq hs').toFeasible =
      flow V U ((1-0)*pair u S T + 0 - pair r U V) +
      ∑ i ∈ range n, flow (near r U V (Y i)) (Y i)
        ((1-0)*occ (near u S T (Z i)) (Z i) - occ (near r U V (Y i)) (Y i)) := by
  exact flux_eq (t := 0) he hr hU hV hp hs hu hS hT hq hs' _ (by simp) (by simp)

/-- Change to a trial assignment based on the second assignment. -/
theorem flux_trial (ht : 0 < t) (ht' : t < 1/2) :
    (assignment he hr hU hV hp hs).flux
      ((assignment he hu hS hT hq hs').toFeasible.trial t ht ht') =
      flow V U ((1-t)*pair u S T + t - pair r U V) +
      ∑ i ∈ range n, flow (near r U V (Y i)) (Y i)
        ((1-t)*occ (near u S T (Z i)) (Z i) - occ (near r U V (Y i)) (Y i)) := by
  apply flux_eq he hr hU hV hp hs hu hS hT hq hs'
  · simp [Feasible.trial]
  · exact (assignment he hu hS hT hq hs').trial_ordinary ht ht'

end
end SpectralEdge.Star
