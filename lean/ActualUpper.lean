module

public import EdgeUpper
public import TraceLimit

/-!
## Unconditional upper edge on the finite Bernoulli probability spaces
-/

@[expose] public section

namespace SpectralEdge.ModelEdge

/-- The second largest eigenvalue modulus of the directed Erdős–Rényi
matrix is at most √d+ε with probability tending to one for every ε>0.
The probability space includes loops, and eigenvalues are repeated
according to their algebraic multiplicities. -/
theorem actual_upper {d : ℝ} (hd : 1 < d) : Upper d :=
  EdgeUpper.of_power_estimate hd (TraceLimit.bounded hd)

end SpectralEdge.ModelEdge
