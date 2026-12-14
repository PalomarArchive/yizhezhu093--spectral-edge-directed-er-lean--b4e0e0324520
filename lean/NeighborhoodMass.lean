module

public import NeighborhoodTests

/-!
# Exact and limiting probabilities of fixed-radius neighborhoods

The ordered labels index disjoint events. Consequently the calculation
works without choosing a representative of any rooted tree isomorphism
class and without assuming a symmetry correction.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace MeasureTheory Filter Topology
open scoped Classical

variable {m n : ℕ} {τ : Ω} {i : Fin n}

def realization (a : OrderedLab m τ i) :=
  Pattern.constraints (present a.val) (absent a.val)

theorem event_union (m : ℕ) (i : Fin n) (τ : Ω) :
    finiteEvent m i τ = ⋃ a : OrderedLab m τ i, realization a := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨ℓ,e,s⟩
    obtain ⟨a,h⟩ := reconstruct e s
    exact ⟨a,(match_iff a.val ω).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,(match_iff a.val ω).mpr h,label_sorted a⟩

theorem realization_disjoint {a b : OrderedLab m τ i} (h : a ≠ b) :
    Disjoint (realization a) (realization b) := by
  apply Set.disjoint_left.mpr
  intro ω ha hb
  have he := (sorted_unique ((match_iff _ ω).mpr ha) ((match_iff _ ω).mpr hb)
    (label_sorted a) (label_sorted b)).2
  apply h
  apply Subtype.ext
  apply Function.Embedding.ext
  intro t
  apply Subtype.ext
  simpa only [label_dst] using he _ (dst_mem t)

theorem mass_eq (d : ℝ) (m : ℕ) (τ : Ω) (i : Fin n) :
    (Bernoulli.law d n).real (finiteEvent m i τ) = mass d m τ n := by
  have h (a : OrderedLab m τ i) : Disjoint (present a.val) (absent a.val) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
  rw [event_union, measureReal_iUnion_fintype (fun _ _ hne => realization_disjoint hne)
    (fun _ => (Set.to_countable _).measurableSet)]
  simp_rw [realization, Pattern.probability d (h _), present_card, absent_card]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold mass
  dsimp only
  have hpos : (orders m τ : ℝ) ≠ 0 := by
    exact_mod_cast (orders_pos m τ).ne'
  rw [← count_labels m τ i, Nat.cast_mul, eq_div_iff hpos]
  ring

/-- The root may depend arbitrarily on the matrix size. -/
theorem event_limit {d : ℝ} (hd : 0 ≤ d) (m : ℕ) (τ : Ω) (i : ∀ n, Fin (n+1)) :
    Tendsto (fun n => (Bernoulli.law d (n+1)).real (finiteEvent m (i n) τ))
      atTop (𝓝 ((law d).real (cylinder m τ))) := by
  simp_rw [mass_eq]
  exact (mass_limit hd m τ).comp (tendsto_add_atTop_nat 1)

end SpectralEdge.Neighborhood
end
