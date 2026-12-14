module

public import Pattern

/-! ## Rooted Bernoulli pattern counts with the symmetry correction -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Pattern
open MeasureTheory Filter Topology Bernoulli

variable {k m c n : ℕ} {d : ℝ}

structure Tests (i : Fin n) (k m c : ℕ) where
  present : Labels i k → Finset (Fin n × Fin n)
  absent : Labels i k → Finset (Fin n × Fin n)
  disjoint : ∀ a, Disjoint (present a) (absent a)
  occupied : ∀ a, (present a).card = k-1
  empty : ∀ a, (absent a).card = 2*m*n-c

namespace Tests
variable {i : Fin n} (T : Tests i k m c)

def count (ω : Ω n) : ℝ :=
  ∑ a, (constraints (T.present a) (T.absent a)).indicator (1 : Ω n → ℝ) ω

theorem expectation (d : ℝ) :
    (∫ ω, T.count ω ∂law d n) = ((n-1).descFactorial (k-1) : ℝ) *
      (prob d n)^(k-1) * (1-prob d n)^(2*m*n-c) := by
  unfold count
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have h (a : Labels i k) :
      (∫ ω, (constraints (T.present a) (T.absent a)).indicator (1 : Ω n → ℝ) ω
        ∂law d n) = (prob d n)^(k-1) * (1-prob d n)^(2*m*n-c) := by
    rw [integral_indicator_one (Set.to_countable _).measurableSet,
      probability d (T.disjoint a), T.occupied, T.empty]
  simp only [h, Finset.sum_const, Finset.card_univ, label_count, nsmul_eq_mul, mul_assoc]

/-- If each successful sample is counted precisely h times, one must
divide the expected number of labeled realizations by h. -/
theorem corrected (d : ℝ) (E : Set (Ω n)) {h : ℝ} (hh : 0 < h)
    (hc : ∀ ω, T.count ω = h * E.indicator (1 : Ω n → ℝ) ω) :
    (law d n).real E = ((n-1).descFactorial (k-1) : ℝ) *
      (prob d n)^(k-1) * (1-prob d n)^(2*m*n-c) / h := by
  rw [← T.expectation, eq_div_iff hh.ne']
  simp_rw [hc]
  rw [integral_const_mul, integral_indicator_one (Set.to_countable _).measurableSet, mul_comm]

/-- Only eventual existence is required, since a small graph may not
have enough vertices to carry the pattern. -/
theorem corrected_limit (hd : 0 ≤ d) (k m c : ℕ) {h : ℝ} (hh : 0 < h)
    (E : ∀ n, Set (Ω n))
    (hc : ∀ᶠ n in atTop, ∃ (i : Fin n) (T : Tests i k m c),
      ∀ ω, T.count ω = h * (E n).indicator (1 : Ω n → ℝ) ω) :
    Tendsto (fun n => (law d n).real (E n)) atTop
      (𝓝 (d^(k-1) * Real.exp (-2*d*m) / h)) := by
  refine ((clipped_factor_limit hd k m c).div_const h).congr' ?_
  filter_upwards [hc] with n hn
  obtain ⟨i,T,ht⟩ := hn
  exact (T.corrected d (E n) hh ht).symm

end Tests
end SpectralEdge.Pattern
end
