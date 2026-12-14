module

public import Eigenlists
public import Bernoulli

/-!
# Spectral statistics for the finite directed Erdős–Rényi model

At size `n`, all probabilities use the product law on the `n²` entries.
There is no common probability space or coupling across sizes. The two
asymptotic inputs are stated separately as `Weak` and `Upper`.
-/

@[expose] public section

namespace SpectralEdge.ModelEdge
open MeasureTheory Filter OrderStatistics Bernoulli
open scoped Topology ENNReal
noncomputable section

variable {n : ℕ}

/-- Characteristic roots, with algebraic multiplicity and in decreasing
order of modulus. -/
def eig (ω : Ω n) := Eigenlists.spectrum (matrix ω)

theorem eig_measurable (i : Fin n) : Measurable (fun ω : Ω n => eig ω i) :=
  measurable_of_countable _

/-- Indexing starts at zero: the second eigenvalue has index 1. -/
def radius (ω : Ω n) (j : ℕ) : ℝ :=
  if h : j < n then ‖eig ω ⟨j, h⟩‖ else 0

def average (f : ℂ → ℝ) (ω : Ω n) : ℝ :=
  (∑ i, f (eig ω i)) / (n : ℝ)

theorem average_roots (f : ℂ → ℝ) (ω : Ω n) :
    average f ω = ((matrix ω).charpoly.roots.map f).sum / (n : ℝ) :=
  congrArg (fun z : ℝ => z / (n : ℝ)) (Eigenlists.spectrum_sum (matrix ω) f)

/-- Weak convergence of the empirical spectral measures in probability. -/
def Weak (d : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ f : ℂ → ℝ, Continuous f → (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
    ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => law d n {ω | δ < |average f ω - ∫ z, f z ∂μ|}) atTop (𝓝 0)

/-- The upper tail of the second largest modulus. -/
def Upper (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω | Real.sqrt d + ε < radius ω 1}) atTop (𝓝 0)

/-- Convergence of every fixed nonleading modulus in probability. -/
def Edge (d : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => law d n {ω | ε < |radius ω j - Real.sqrt d|}) atTop (𝓝 0)

theorem radius_order {i j : ℕ} (ω : Ω n) (hij : i ≤ j) (hj : j < n) :
    radius ω j ≤ radius ω i := by
  simp only [radius, dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
  exact Eigenlists.ordered (matrix ω)
    (show (⟨i, lt_of_le_of_lt hij hj⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)

/-- Sample-wise bound. The auxiliary list uses the same matrix at its
own size and zeros at all other sizes, solely to apply the deterministic
counting inequality from `OrderStatistics`. -/
theorem cutoff_average_le {j : ℕ} (hj : j < n) {ω : Ω n} {r : ℝ}
    (h : radius ω j ≤ r) : average (cutoff r) ω ≤ (j : ℝ) / n := by
  let A : ∀ m : ℕ, Ω n → Matrix (Fin m) (Fin m) ℂ :=
    fun m ω => if e : n = m then e ▸ matrix ω else 0
  have hmod : modulus (Eigenlists.spectra A) n ω j ≤ r := by
    simpa [modulus, Eigenlists.spectra, A, eig, radius] using h
  simpa [average, eig, empirical, Eigenlists.spectra, A] using
    empirical_le_of_modulus_le (Eigenlists.sorted_spectra A) hj hmod

variable {d : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- The proportion outside the closed disk of radius `r`, with algebraic
multiplicities. -/
def proportion (r : ℝ) (ω : Ω n) : ℝ :=
  ((Finset.univ.filter (fun i => r < ‖eig ω i‖)).card : ℝ) / n

theorem cutoff_average_le_proportion (r : ℝ) (ω : Ω n) :
    average (cutoff r) ω ≤ proportion r ω := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact (cutoff_bounds r _).2
  · next h => exact (cutoff_zero (not_lt.mp h)).le

/-- With probability tending to one a fixed positive proportion of
eigenvalues have modulus greater than any fixed `r < √d`. -/
theorem positive_proportion (hw : Weak d μ)
    (hin : ∀ z : ℂ, ‖z‖ ≤ Real.sqrt d → ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε))
    {r : ℝ} (hr : r < Real.sqrt d) :
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => law d n {ω | proportion r ω < b}) atTop (𝓝 0) := by
  have heq : ‖(Real.sqrt d : ℂ)‖ = Real.sqrt d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d)]
  let c := ∫ w, cutoff r w ∂μ
  have hc : 0 < c := cutoff_integral_pos (hin _ heq.le) (hr.trans_eq heq.symm)
  refine ⟨c / 2, half_pos hc, ?_⟩
  have hbad := hw (cutoff r) (cutoff_continuous r) (cutoff_bounds r)
    (c / 2) (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards with n
  apply measure_mono
  intro ω hω
  have htest : average (cutoff r) ω < c / 2 :=
    (cutoff_average_le_proportion r ω).trans_lt hω
  change c / 2 < |average (cutoff r) ω - c|
  exact lt_abs.mpr (Or.inr (by linarith))

/-- Each fixed index must clear every cutoff lying below a point of the
limiting support. No upper bound on the eigenvalues is needed here. -/
theorem lower_tail (hw : Weak d μ) {r : ℝ} {z : ℂ}
    (hz : ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) (hr : r < ‖z‖)
    (j : ℕ) :
    Tendsto (fun n => law d n {ω | radius ω j ≤ r}) atTop (𝓝 0) := by
  let c := ∫ w, cutoff r w ∂μ
  have hc : 0 < c := cutoff_integral_pos hz hr
  have hsmall : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hj := hsmall.eventually_lt_const (half_pos hc)
  have hbad := hw (cutoff r) (cutoff_continuous r) (cutoff_bounds r)
    (c / 2) (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop j, hj] with n hn hjn
  apply measure_mono
  intro ω hω
  have htest : average (cutoff r) ω < c / 2 :=
    (cutoff_average_le hn hω).trans_lt hjn
  change c / 2 < |average (cutoff r) ω - c|
  exact lt_abs.mpr (Or.inr (by linarith))

/-- Outer containment follows from the upper-tail estimate at index 1,
using the same cutoff rather than a subsequence argument. -/
theorem outer (hw : Weak d μ) (hu : Upper d)
    (z : ℂ) (hz : ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) :
    ‖z‖ ≤ Real.sqrt d := by
  by_contra! h
  let ε := (‖z‖ - Real.sqrt d) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  have hh : Real.sqrt d + ε < ‖z‖ := by dsimp [ε]; linarith
  have hlim := (lower_tail hw hz hh 1).add (hu ε hε)
  have hfalse : (1 : ℝ≥0∞) ≤ 0 + 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    apply le_trans _ (measure_union_le _ _)
    rw [← measure_univ (μ := law d n)]
    exact measure_mono (fun ω _ => le_or_gt (radius ω 1) (Real.sqrt d + ε))
  simp at hfalse

/-- The lower support inclusion and the two asymptotic inputs imply the edge. -/
theorem edge (hd : 1 < d) (hw : Weak d μ) (hu : Upper d)
    (hin : ∀ z : ℂ, ‖z‖ ≤ Real.sqrt d → ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball z ε)) :
    Edge d := by
  intro j hj ε hε
  let R := Real.sqrt d
  have hR : 0 < R := Real.sqrt_pos.mpr (zero_lt_one.trans hd)
  have heq : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hlo := lower_tail hw (hin R heq.le)
    (show R - ε < ‖(R : ℂ)‖ by rw [heq]; linarith) j
  have hlim := hlo.add (hu ε hε)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  change radius ω j ≤ R - ε ∨ R + ε < radius ω 1
  change ε < |radius ω j - R| at hω
  rcases lt_abs.mp hω with h | h
  · exact Or.inr ((show R + ε < radius ω j by linarith).trans_le
      (radius_order ω hj hn))
  · exact Or.inl (by linarith)

/-- Each zero row contributes at least one zero to the characteristic
roots, with multiplicities. All tests below are nonnegative and 1 at 0. -/
theorem zero_rows_test (ω : Ω n) {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (h0 : f 0 = 1) :
    (zeroRows ω : ℝ) / n ≤ average f ω := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : zeroRows ω ≤ (Finset.univ.filter (fun i => eig ω i = 0)).card :=
    Eigenlists.zero_rows_le (matrix ω)
  apply le_trans (Nat.cast_le.mpr h)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  split
  · next he => rw [he, h0]
  · exact hf _

/-- The atom at zero contains at least the limiting proportion of zero rows. -/
theorem zero_atom (hd : 1 < d) (hw : Weak d μ) :
    ENNReal.ofReal (Real.exp (-d)) ≤ μ {0} := by
  let b := Real.exp (-d)
  let f (k : ℕ) (z : ℂ) := max 0 (1 - (k : ℝ) * ‖z‖)
  have hcont (k : ℕ) : Continuous (f k) := by unfold f; fun_prop
  have hbds (k : ℕ) (z : ℂ) : 0 ≤ f k z ∧ f k z ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  have hmajor (k : ℕ) (n : ℕ) (ω : Ω n) :
      (zeroRows ω : ℝ) / n ≤ average (f k) ω := by
    exact zero_rows_test ω (fun z => (hbds k z).1) (by simp [f])
  have hlower (k : ℕ) : b ≤ ∫ z, f k z ∂μ := by
    refine le_of_not_gt fun h => ?_
    let c := ∫ z, f k z ∂μ
    let δ := (b - c) / 3
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
    have hlim := (zeroRows_concentration hd δ hδ).add
      (hw (f k) (hcont k) (hbds k) δ hδ)
    have hfalse : (1 : ℝ≥0∞) ≤ 0 + 0 := by
      apply ge_of_tendsto hlim
      filter_upwards with n
      apply le_trans _ (measure_union_le _ _)
      rw [← measure_univ (μ := law d n)]
      apply measure_mono
      intro ω _
      change δ < |(zeroRows ω : ℝ) / n - b| ∨ δ < |average (f k) ω - c|
      by_cases hdev : δ < |(zeroRows ω : ℝ) / n - b|
      · exact Or.inl hdev
      · have ht := (abs_le.mp (not_lt.mp hdev)).1
        right
        apply lt_abs.mpr
        left
        dsimp [δ] at ht hδ ⊢
        linarith [hmajor k n ω]
    simp at hfalse
  have hlim : Tendsto (fun k => ∫ z, f k z ∂μ) atTop (𝓝 (μ.real {0})) := by
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℂ))]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (hcont k).aestronglyMeasurable) (integrable_const (1 : ℝ)) ?_ ?_
    · intro k
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hbds k z).1]
      exact (hbds k z).2
    · filter_upwards with z
      apply EventuallyEq.tendsto
      by_cases hz : z = 0
      · filter_upwards with k
        simp [f, hz]
      · have hp := norm_pos_iff.mpr hz
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (eventually_ge_atTop (1 / ‖z‖))] with k hk
        have hh : 1 ≤ (k : ℝ) * ‖z‖ := (div_le_iff₀ hp).mp hk
        simp only [Set.indicator, Set.mem_singleton_iff, if_neg hz]
        exact max_eq_left (sub_nonpos.mpr hh)
  have h : b ≤ μ.real {0} := ge_of_tendsto hlim (Eventually.of_forall hlower)
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le

end
end SpectralEdge.ModelEdge
