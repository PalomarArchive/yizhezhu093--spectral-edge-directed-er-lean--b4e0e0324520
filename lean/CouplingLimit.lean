module

public import GreenBounds
public import TreeRadial
public import Bernoulli

/-!
## From fixed-depth couplings to convergence of expected traces

A coupling may vary with the matrix size, the chosen root and the
comparison depth. Only the average failure probability at each *fixed*
depth needs to vanish with size. On matched neighborhoods the observable
error is controlled by a function of the tree, tending to zero almost
surely as depth increases. Boundedness of the observables permits clipping
that error before applying dominated convergence.
-/

@[expose] public section

namespace SpectralEdge.CouplingLimit
open MeasureTheory Filter Topology
noncomputable section

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A coupling matching a prescribed local relation outside a measurable
failure set. The relation itself does not involve a limit. -/
structure Link (P : Measure Ω) (Q : Measure Ξ) (R : Ω → Ξ → Prop) where
  joint : Measure (Ω × Ξ)
  [prob : IsProbabilityMeasure joint]
  fst : joint.map Prod.fst = P
  snd : joint.map Prod.snd = Q
  bad : Set (Ω × Ξ)
  bad_meas : MeasurableSet bad
  good : ∀ p, p ∉ bad → R p.1 p.2

attribute [instance] Link.prob

variable {P : Measure Ω} {Q : Measure Ξ} {R : Ω → Ξ → Prop} {B : ℝ}

def Link.failure (L : Link P Q R) := L.joint.real L.bad

def clipped (B x : ℝ) := min (2*B) |x|

private theorem clip_bound (hB : 0 ≤ B) (x : ℝ) : |clipped B x| ≤ 2 * B := by
  rw [clipped, abs_of_nonneg (le_min (by positivity) (abs_nonneg _))]
  exact min_le_left _ _

private theorem clip_meas {e : Ξ → ℝ} (he : Measurable e) (B : ℝ) :
    Measurable (fun τ => clipped B (e τ)) := measurable_const.min he.norm

private theorem bounded_int {A : Type} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {X : A → ℝ} (hm : Measurable X) (hb : ∀ x, |X x| ≤ B) :
    Integrable X μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

private theorem marginal {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure C} {f : A → C} (hf : Measurable f)
    (hm : μ.map f = ν) {g : C → ℝ} (hg : Measurable g) :
    (∫ a, g (f a) ∂μ) = ∫ c, g c ∂ν := by
  rw [← hm]
  exact (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm

/-- One root, one depth. The unmatched part costs at most 2B times
the probability of failure, and the matched part costs the clipped error. -/
theorem Link.estimate (L : Link P Q R) {X : Ω → ℝ} {Y e : Ξ → ℝ}
    (hB : 0 ≤ B) (hx : Measurable X) (hy : Measurable Y) (he : Measurable e)
    (bx : ∀ ω, |X ω| ≤ B) (by' : ∀ τ, |Y τ| ≤ B)
    (local_bound : ∀ ω τ, R ω τ → |X ω - Y τ| ≤ e τ) :
    |(∫ ω, X ω ∂P) - ∫ τ, Y τ ∂Q| ≤
      (∫ τ, clipped B (e τ) ∂Q) + L.failure * (2*B) := by
  let x (p : Ω × Ξ) := X p.1
  let y (p : Ω × Ξ) := Y p.2
  let g (p : Ω × Ξ) := clipped B (e p.2)
  let b := L.bad.indicator (fun _ => 2*B)
  have ix : Integrable x L.joint := bounded_int (hx.comp measurable_fst) (fun p => bx p.1)
  have iy : Integrable y L.joint := bounded_int (hy.comp measurable_snd) (fun p => by' p.2)
  have ig : Integrable g L.joint :=
    bounded_int ((clip_meas he B).comp measurable_snd) (fun _ => clip_bound hB _)
  have ib : Integrable b L.joint := (integrable_const _).indicator L.bad_meas
  have hb (p : Ω × Ξ) : ‖x p - y p‖ ≤ g p + b p := by
    have hp : |x p - y p| ≤ 2*B :=
      (abs_sub _ _).trans ((add_le_add (bx _) (by' _)).trans_eq (two_mul _).symm)
    rw [Real.norm_eq_abs]
    unfold g b clipped
    by_cases h : p ∈ L.bad
    · rw [Set.indicator_of_mem h]
      exact hp.trans (le_add_of_nonneg_left (le_min (by positivity) (abs_nonneg _)))
    · rw [Set.indicator_of_notMem h, add_zero]
      exact le_min hp ((local_bound _ _ (L.good p h)).trans (le_abs_self _))
  have dh : |(∫ p, x p ∂L.joint) - ∫ p, y p ∂L.joint| ≤ ∫ p, g p + b p ∂L.joint := by
    rw [← integral_sub ix iy, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (ix.sub iy).norm (ig.add ib) hb)
  rw [integral_add ig ib] at dh
  unfold x y g b at dh
  rw [marginal measurable_fst L.fst hx, marginal measurable_snd L.snd hy,
    marginal measurable_snd L.snd (clip_meas he B), integral_indicator_const _ L.bad_meas,
    smul_eq_mul] at dh
  exact dh

private theorem average_bound {n : ℕ} (hn : 0 < n)
    (x p : Fin n → ℝ) (y a b : ℝ) (h : ∀ i, |x i - y| ≤ a + p i * b) :
    |(∑ i, x i) / n - y| ≤ a + ((∑ i, p i) / n) * b := by
  have h₀ : 0 < (n : ℝ) := by positivity
  have he : (∑ i, x i) / n - y = (∑ i, (x i - y)) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ y h₀.ne']
  rw [he, abs_div, abs_of_pos h₀, div_le_iff₀ h₀]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul]
  apply le_of_eq
  field_simp

theorem clipped_limit [IsProbabilityMeasure Q] {e : ℕ → Ξ → ℝ} (hB : 0 ≤ B)
    (he : ∀ m, Measurable (e m)) (hz : ∀ᵐ τ ∂Q, Tendsto (fun m => e m τ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ τ, clipped B (e m τ) ∂Q) atTop (𝓝 0) := by
  have hlim : ∀ᵐ τ ∂Q, Tendsto (fun m => clipped B (e m τ)) atTop (𝓝 0) := by
    filter_upwards [hz] with τ hτ
    simpa [clipped, min_eq_right (show 0 ≤ 2*B by positivity)] using
      ((tendsto_const_nhds (x := 2*B)).min hτ.abs)
  have h := tendsto_integral_of_dominated_convergence (fun _ : Ξ => 2*B)
    (fun m => (clip_meas (he m) B).aestronglyMeasurable) (integrable_const _)
    (fun m => Eventually.of_forall fun τ =>
      (Real.norm_eq_abs _).trans_le (clip_bound hB (e m τ))) hlim
  simpa using h

/-- Expected averages of uniformly bounded real observables converge from
couplings of fixed-radius neighborhoods. Neither mutual independence of
the finite roots nor a coupling simultaneous in all depths is needed. -/
theorem average [IsProbabilityMeasure Q]
    {W : ℕ → Type} [∀ n, MeasurableSpace (W n)]
    {μ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin n → W n → ℝ} {Y : Ξ → ℝ}
    {Rel : ℕ → ∀ n, Fin n → W n → Ξ → Prop}
    (L : ∀ m n i, Link (μ n) Q (Rel m n i))
    (hbad : ∀ m, Tendsto (fun n => (∑ i, (L m n i).failure) / n) atTop (𝓝 0))
    (hB : 0 ≤ B) (hx : ∀ n i, Measurable (X n i)) (hy : Measurable Y)
    (bx : ∀ n i ω, |X n i ω| ≤ B) (by' : ∀ τ, |Y τ| ≤ B)
    {e : ℕ → Ξ → ℝ} (he : ∀ m, Measurable (e m))
    (hz : ∀ᵐ τ ∂Q, Tendsto (fun m => e m τ) atTop (𝓝 0))
    (local_bound : ∀ m n i ω τ, Rel m n i ω τ → |X n i ω - Y τ| ≤ e m τ) :
    Tendsto (fun n => ∫ ω, (∑ i, X n i ω) / n ∂μ n) atTop (𝓝 (∫ τ, Y τ ∂Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨m, hm⟩ := ((clipped_limit hB he hz).eventually_lt_const hhalf).exists
  have hb := (hbad m).mul_const (2*B)
  rw [zero_mul] at hb
  filter_upwards [eventually_gt_atTop (0 : ℕ), hb.eventually_lt_const hhalf] with n hn h
  rw [Real.dist_eq, integral_div, integral_finsetSum _
    (fun i _ => bounded_int (hx n i) (bx n i))]
  exact (average_bound hn (fun i => ∫ ω, X n i ω ∂μ n)
    (fun i => (L m n i).failure) (∫ τ, Y τ ∂Q) (∫ τ, clipped B (e m τ) ∂Q) (2*B)
    (fun i => (L m n i).estimate hB (hx n i) hy (he m) (bx n i) by'
      (local_bound m n i))).trans_lt ((add_lt_add hm h).trans_eq (add_halves ε))

/-- The tree observable corresponding to a single paired entry. -/
def treePaired (r η : ℝ) (τ : TreeSpace.Ω) :=
  Star.pair r (TreeSpace.branchSum η (TreeSpace.limit r η) false τ)
    (TreeSpace.branchSum η (TreeSpace.limit r η) true τ) / r

variable {d r η : ℝ} {w : ℂ}

private theorem tree_bounds (hd : 1 < d) (hr : 0 < r) (hη : 0 < η) :
    Measurable (treePaired r η) ∧ ∀ τ, |treePaired r η τ| ≤ 1 / η := by
  let A := TreeSpace.star hd hr hr hη
  have he : treePaired r η = fun τ => A.val false τ / r := by
    funext τ
    exact congrArg (fun x => x/r) (TreeSpace.val_false (zero_lt_one.trans hd).le hη
      (TreeSpace.limit r η) (TreeSpace.limit r η) (TreeSpace.limit_meas r η)
      (TreeSpace.limit_meas r η) (fun ω => (TreeSpace.limit_bounds hr hη ω).1)
      (fun ω => (TreeSpace.limit_bounds hr hη ω).1)
      (TreeSpace.recursion hd hr hη) (TreeSpace.recursion hd hr hη) τ).symm
  rw [he]
  constructor
  · have hm : Measurable (A.val false) := measurable_const.div (measurable_const.add
      (((Joint.coord_meas false).comp A.mu).mul ((Joint.coord_meas false).comp A.mv)))
    exact hm.div_const r
  intro τ
  let U := Joint.coord false (A.U τ)
  let V := Joint.coord false (A.V τ)
  have hu : η ≤ U := A.lowerU false τ
  have hv : η ≤ V := A.lower false τ
  have hp : 0 < U := hη.trans_le hu
  have hq : 0 < V := hη.trans_le hv
  change |Star.pair r U V / r| ≤ 1 / η
  rw [abs_of_pos (div_pos (Star.pair_pos hr hp hq) hr)]
  have eq : Star.pair r U V / r = r / (r^2+U*V) := by
    unfold Star.pair
    field_simp
  rw [eq, div_le_div_iff₀ (by positivity) hη]
  nlinarith [mul_le_mul hu hv hη.le hp.le, sq_nonneg (r-η), sq_nonneg r, sq_nonneg η]

/-- Application to the actual paired-resolvent trace. The finite and
tree observables both satisfy the same deterministic 1/η bound. -/
theorem paired_trace (hd : 1 < d) (hr : 0 < r) (hη : 0 < η) (hw : ‖w‖ = 1)
    {Rel : ℕ → ∀ n, Fin n → Bernoulli.Ω n → TreeSpace.Ω → Prop}
    (L : ∀ m n i, Link (Bernoulli.law d n) (TreeSpace.law d) (Rel m n i))
    (hbad : ∀ m, Tendsto (fun n => (∑ i, (L m n i).failure) / n) atTop (𝓝 0))
    {e : ℕ → TreeSpace.Ω → ℝ} (he : ∀ m, Measurable (e m))
    (hz : ∀ᵐ τ ∂TreeSpace.law d, Tendsto (fun m => e m τ) atTop (𝓝 0))
    (local_bound : ∀ m n i ω τ, Rel m n i ω τ →
      |BlockGreen.paired (Bernoulli.matrix ω) w η r i - treePaired r η τ| ≤ e m τ) :
    Tendsto (fun n => ∫ ω, BlockGreen.radial (Bernoulli.matrix ω) w η r
      ∂Bernoulli.law d n) atTop (𝓝 (TreeSpace.regular d r η / r)) := by
  obtain ⟨hy,by'⟩ := tree_bounds hd hr hη
  have h := average (X := fun _ i ω => BlockGreen.paired (Bernoulli.matrix ω) w η r i)
    L hbad (by positivity : 0 ≤ 1/η)
    (fun _ _ => measurable_of_countable _) hy
    (fun _ i ω => BlockGreen.paired_bound (Bernoulli.matrix ω) hw hη r i) by'
    he hz local_bound
  simp only [treePaired, integral_div] at h
  simp only [BlockGreen.radial_average _ _ _ hη, integral_div, TreeSpace.regular]
  exact h



end
end SpectralEdge.CouplingLimit
