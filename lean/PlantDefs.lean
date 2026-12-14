module

public import HeavyLaw

/-! # Independent arrays for the planted-vertex exposures -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Plant
open Bernoulli MeasureTheory

abbrev Index (n : ℕ) := Fin n × Bool
abbrev Grid (n : ℕ) := Index n → (Fin n → Bool)
abbrev Tag (n : ℕ) := Index n → Bool

variable {n : ℕ}

def baseline (d : ℝ) (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ => bit d n)

instance (d : ℝ) (n : ℕ) : IsProbabilityMeasure (baseline d n) := by
  unfold baseline
  infer_instance

/-- A contains all candidate and all heavy indices. The C-by-C block
and all entries not joining A to C are retained from the base. -/
def merge (C A : Finset (Fin n)) (base : Ω n) (grid : Grid n) : Ω n :=
  fun e => if e.1 ∈ A ∧ e.2 ∈ C then grid (e.1,false) e.2
    else if e.2 ∈ A ∧ e.1 ∈ C then grid (e.2,true) e.1 else base e

def accepted (V : Finset (Fin n)) (tag : Tag n) :=
  V.filter fun i => tag (i,false) = true ∧ tag (i,true) = true

end SpectralEdge.Plant
end
