module

public import TreeSpace
public import StarContraction

/-! ## Finite-depth iterations on a directed tree -/

@[expose] public section

namespace SpectralEdge.TreeSpace
open Finset Star
noncomputable section

/-- At depth n below the current vertex, every present vertex has at
most K(k+n+1) children of each sign. The original depth is k. -/
def GoodAt (K : ℝ) : ℕ → ℕ → Ω → Prop
  | k, 0, ω => ∀ b, (count b ω : ℝ) ≤ K*((k : ℝ)+1)
  | k, n+1, ω => ∀ b, ∀ i < count b ω, GoodAt K (k+1) n (branch (b,i) ω)

def Good (K : ℝ) (ω : Ω) := ∀ n, GoodAt K 0 n ω

/-- The two sums use disjoint sets of child labels. -/
def branchSum (η : ℝ) (f : Ω → ℝ) (b : Bool) (ω : Ω) :=
  η + ∑ i ∈ range (count b ω), f (branch (b,i) ω)

/-- False is outgoing and true is incoming at an unprimed coordinate.
At a primed coordinate the two lists exchange roles. Edge reversal
preserves their joint law, also for two radii. The initial value 1/η
is a boundary message, not the diagonal of a full isolated pair. -/
def iter (r η : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1/η
  | n+1, ω => msg r (branchSum η (iter r η n) false ω) (branchSum η (iter r η n) true ω)

end
end SpectralEdge.TreeSpace
