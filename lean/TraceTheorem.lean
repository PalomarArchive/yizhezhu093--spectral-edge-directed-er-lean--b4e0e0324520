module

public import GreenTransfer
public import NeighborhoodMass
public import TreeGreen

/-! # The expected paired resolvent of the directed Bernoulli model

There are no local convergence or coupling assumptions in this theorem.
The neighborhood comparison is made for fixed positive regularization.
-/

@[expose] public section

namespace SpectralEdge.Neighborhood
open MeanGreen

theorem actual_trace {d : ℝ} (hd : 1 < d) : PositiveTrace d := by
  intro η he w hw r hr
  exact local_trace hd hr he hw (cylinder_pos hd)
    (fun m _ i j τ => (mass_eq d m τ i).trans (mass_eq d m τ j).symm)
    (fun m τ => event_limit (zero_lt_one.trans hd).le m τ (fun _ => 0))
    (TreeGreen.err_meas η) (TreeGreen.err_limit hd he)
    (fun _ _ _ _ _ _ h => TreeGreen.match_bound hr he hw h)

theorem trace_limit {d : ℝ} (hd : 1 < d) : TraceLimit d :=
  all_rays (actual_trace hd)

end SpectralEdge.Neighborhood
