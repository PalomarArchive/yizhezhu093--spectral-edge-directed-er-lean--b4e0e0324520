module

public import PlantArray
public import PlantTrial
public import PlantRefresh

/-! # The probability of failure after conditioning on a history -/

@[expose] public section

namespace SpectralEdge.Plant
open MeasureTheory Finset Function Matrix SingularUpdate Bernoulli
noncomputable section
open scoped Classical

variable {n k : ℕ} (σ : Equiv.Perm (Fin n)) (I A : Finset (Fin n)) (base : Ω n) (z : ℂ)

def failures (k j : ℕ) (κ b : ℝ) : Set (Grid n) :=
  if h : k+1 ≤ n then
    {x | colFailure (stream σ I A base z k x)
      (column (stream σ I A base z (k+1) x)) j (embed σ k (by omega)) I κ b} ∪
    {x | rowFailure (stream σ I A base z k x)
      (column (stream σ I A base z (k+1) x)) (stream σ I A base z (k+1) x 0)
        j (embed σ (k+1) h) I κ b}
  else ∅

theorem failures_old (h : k+1 ≤ n) {u : ℕ} (hu : u < k)
    (j : ℕ) (κ b : ℝ) (x : Grid n) (y : Fin n → Bool) (a : Bool) :
    update x (embed σ (k+1) h 0,a) y ∈ failures σ I A base z u j κ b ↔
      x ∈ failures σ I A base z u j κ b := by
  simp only [failures,dif_pos (show u+1 ≤ n by omega),Set.mem_union,
    Set.mem_setOf_eq,stream_old σ I A base z h hu.le,
    stream_old σ I A base z h (show u+1 ≤ k by omega)]

variable {κ b d : ℝ}
theorem failure_bound (μ : Index n → Measure (Fin n → Bool)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : ℕ) (h : k+1 ≤ n) (hd : Disjoint I A) (hv : embed σ (k+1) h 0 ∈ A)
    (hκ : 0 < κ) (hb : 0 < b) (hp : 0 < d) (hp' : d ≤ (n:ℝ)/2)
    (hc : ∀ a, Controlled (μ (embed σ (k+1) h 0,a)) d) (E : Set (Grid n))
    (he : ∀ a x y, update x (embed σ (k+1) h 0,a) y ∈ E ↔ x ∈ E) :
    (Measure.pi μ).real (E ∩ failures σ I A base z k j κ b) ≤
      (8000 / Real.sqrt (κ*d)) * (Measure.pi μ).real E := by
  rw [failures,dif_pos h,Set.inter_union_distrib_left]
  apply le_trans (measureReal_union_le _ _)
  rw [show (8000:ℝ) = 4000 + 4000 by norm_num,add_div,add_mul]
  apply add_le_add
  · refine conditional μ _ _ _ (he true) ?_
    intro x _
    obtain ⟨c,hy⟩ := stream_column σ I A base z h hd hv x
    simp only [Set.mem_setOf_eq,stream_old σ I A base z h le_rfl,hy]
    exact chance_col _ _ _ _ _ hκ hb hp hp' (hc true)
  · refine conditional μ _ _ _ (he false) ?_
    intro x _
    obtain ⟨c,hy⟩ := stream_row σ I A base z h hd hv x
    simp only [Set.mem_setOf_eq,stream_old σ I A base z h le_rfl,
      stream_column_old σ I A base z h,hy]
    exact chance_row _ _ _ _ _ _ hκ hb hp hp' (hc false)

end
end SpectralEdge.Plant
