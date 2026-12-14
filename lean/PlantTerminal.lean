module

public import PlantProcess
public import PlantTags

/-! # Probability of failure to reach the bottom of the spectrum -/

@[expose] public section

namespace SpectralEdge.Plant.Plan
open MeasureTheory Finset Bernoulli
noncomputable section

variable {n : ℕ} {d D q a c K : ℝ} (P : Plan n)

/-- This probability is conditional on all the acceptance labels and
the base array, and is uniform over their values. -/
theorem terminal (s : Split d D n) (T V : Finset (Fin n)) (tag : Tag n)
    (hT : ∀ i : Fin n, i.val < P.H → P.σ i ∈ T)
    (hV : ∀ i : Fin n, P.H ≤ i.val → i.val < P.H + P.N → P.σ i ∈ accepted V tag)
    (hA : P.A = V ∪ T) (hI : Disjoint P.I P.A) (hv : Disjoint V T)
    (hn : P.m + (P.N + P.H) = n) (hl : 4 ≤ P.L) (hl' : P.L ≤ P.N) (hh : 8*P.L ≤ P.H)
    (hr : 4*P.r ≤ P.N+1) (hk : 0 < P.κ) (hb : P.b = threshold n P.N K)
    (hD : 0 < D) (hD' : D ≤ (n:ℝ)/2) (hq : 0 < q) (hq' : q ≤ (n:ℝ)/2)
    (ha : 2 ≤ a) (hc : 2 ≤ c)
    (ha' : a^8 * (8000 / Real.sqrt (P.κ*D)) ≤ 1)
    (hc' : c^8 * (8000 / Real.sqrt (P.κ*q)) ≤ 1) :
    (Measure.pi (rowLaw s q T tag)).real {x | P.height (P.N+P.H) x ≠ 0} ≤
      1/a^(3*P.L) + 2/c^4 := by
  let μ := rowLaw s q T tag
  have he (t : ℕ) (ht : t < P.N-P.L) : P.Rate μ t a D := by
    have hrm : P.m+t+1 ≤ n := by omega
    have hmem : embed P.σ (P.m+t+1) hrm 0 ∈ accepted V tag := by
      rw [embed_apply]
      exact hV _ (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero]; omega)
    refine ⟨hrm,?_,hI,hk,hD,hD',?_,ha'⟩
    · rw [hA]
      exact mem_union_left _ (mem_filter.mp hmem).1
    exact fun b => row_accepted s q hmem hv b
  have hf (t : ℕ) (ht : t < P.H) : P.Rate μ (P.N+t) c q := by
    have hrm : P.m+(P.N+t)+1 ≤ n := by omega
    have hmem : embed P.σ (P.m+(P.N+t)+1) hrm 0 ∈ T := by
      rw [embed_apply]
      exact hT _ (by simp only [Fin.val_zero]; omega)
    refine ⟨hrm,?_,hI,hk,hq,hq',?_,hc'⟩
    · rw [hA]
      exact mem_union_right _ hmem
    intro b E
    rw [show μ _ = baseline q n from row_heavy s q tag hmem b]
    linarith [measureReal_nonneg (μ := baseline q n) (s := E)]
  have hp (t j : ℕ) (_ : P.attempt t j) : 0 < P.b t j := by rw [hb]; exact threshold_pos _ _ _ _ _
  simpa only [Set.compl_univ,measureReal_empty,zero_add] using
    (P.epochs μ ha hc hl hl' hh hr hp he hf).terminal

end
end SpectralEdge.Plant.Plan
