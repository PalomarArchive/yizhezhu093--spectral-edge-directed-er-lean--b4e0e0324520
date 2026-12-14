module

public import LocalError
public import FiniteObserve
public import Neighborhood

/-! Pass from convergence on single rooted patterns to the mean trace. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.LocalTests
open MeasureTheory Filter Topology CouplingLimit
variable {W : ℕ → Type} [∀ n, MeasurableSpace (W n)] [∀ n, Fintype (W n)]
  [∀ n, MeasurableSingletonClass (W n)] {T : Type} [MeasurableSpace T]
  {P : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (P n)]
  {Q : Measure T} [IsProbabilityMeasure Q]

theorem matched_limit (A : ∀ n, Test (P n) Q)
    (hc : ∀ τ, Tendsto (fun n => (A n).mass τ) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ τ, (A n).mass τ ∂Q) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := Q)
    (fun _ => (1 : ℝ)) (fun n => (A n).int_mass.aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun τ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((A n).mass_bounds τ).1]
      exact ((A n).mass_bounds τ).2) (Eventually.of_forall hc)
  simpa using h

private theorem avg_le {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {x c : ℝ}
    (h : ∀ i, |f i - x| ≤ c) : |(∑ i, f i) / n - x| ≤ c := by
  have hp : (0:ℝ) < n := by positivity
  have ha : (∑ i, f i) / n - x = (∑ i, (f i - x)) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ x hp.ne']
  rw [ha, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem transfer (A : ∀ _m n : ℕ, Fin n → Test (P n) Q)
    (hunif : ∀ m n (i j : Fin n), (A m n i).mass = (A m n j).mass)
    (hc : ∀ m τ, Tendsto (fun n => (A m (n+1) 0).mass τ) atTop (𝓝 1))
    {X : ∀ n, Fin n → W n → ℝ} {Y : T → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (bx : ∀ n i ω, |X n i ω| ≤ B) (by' : ∀ τ, |Y τ| ≤ B)
    (iy : Integrable Y Q)
    {e : ℕ → T → ℝ} (he : ∀ m, Measurable (e m))
    (hz : ∀ᵐ τ ∂Q, Tendsto (fun m => e m τ) atTop (𝓝 0))
    (hb : ∀ m n i τ ω, ω ∈ (A m n i).E τ → |X n i ω - Y τ| ≤ e m τ) :
    Tendsto (fun n => ∫ ω, (∑ i, X n i ω) / n ∂P n) atTop (𝓝 (∫ τ, Y τ ∂Q)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := ((clipped_limit hB he hz).eventually_lt_const (half_pos hε)).exists
  let g := fun m τ => clipped B (e m τ)
  have hn (τ) : 0 ≤ g m τ := le_min (by positivity) (abs_nonneg _)
  have hi : Integrable (g m) Q := by
    have hmeas : Measurable (g m) := measurable_const.min (he m).norm
    refine (integrable_const (μ := Q) (2*B)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn τ)]
    exact min_le_left _ _
  have hh := matched_limit (P := fun n => P (n+1)) (fun n => A m (n+1) 0) (hc m)
  have hl := (hh.const_sub 1).const_mul (2*B)
  rw [sub_self, mul_zero] at hl
  filter_upwards [hl.eventually_lt_const (half_pos hε)] with n h
  rw [Real.dist_eq, integral_div, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine lt_of_le_of_lt (avg_le (Nat.succ_pos n) ?_) ((add_lt_add h hm).trans_eq (add_halves ε))
  intro i
  rw [← hunif m (n+1) i 0]
  apply (A m (n+1) i).estimate (bx _ i) by' iy hi hn
  intro τ ω hω
  refine le_min ?_ ((hb m _ i τ ω hω).trans (le_abs_self _))
  exact (abs_sub _ _).trans ((add_le_add (bx _ i ω) (by' τ)).trans_eq (two_mul B).symm)

end SpectralEdge.LocalTests
end
