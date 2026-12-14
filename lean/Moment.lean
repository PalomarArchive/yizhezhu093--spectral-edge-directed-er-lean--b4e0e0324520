module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

open Filter Topology Real

/-!
## The small positive moment argument (Section 6, last subsection)

We separate the scalar proofs from the probabilistic hypotheses.  In
particular the compactness/Poisson-law inputs below are hypotheses, not
theorems about a random tree.  All bounds here are uniform in η on the
specified interval.
-/

namespace SpectralEdge.Moment

/-- After multiplying the first endpoint identity by exp(d(a+b)). -/
theorem endpoint_rescale {d a b : ℝ}
    (h : a = exp (-(d*b)) * (1 - exp (-(d*a)))) :
    exp (d*a) - 1 = a * exp (d*a + d*b) := by
  calc
    exp (d*a) - 1 =
        exp (-(d*b)) * (1 - exp (-(d*a))) * exp (d*a + d*b) := by
          rw [exp_neg, exp_neg, exp_add]
          field_simp [(exp_pos (d*a)).ne', (exp_pos (d*b)).ne']
    _ = a * exp (d*a + d*b) := by rw [← h]

/-- If infinity has positive mass a, then X lives on {0, ∞}.
Use strict convexity of the exponential instead of its integral formula. -/
theorem two_point {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (ea : a = exp (-(d*b)) * (1 - exp (-(d*a))))
    (eb : b = exp (-(d*a)) * (1 - exp (-(d*b)))) :
    a = b := by
  by_contra hne
  have hb := ha.trans_le hab
  have hi := strictConvexOn_exp.secant_strict_mono
    (Set.mem_univ 0) (Set.mem_univ (d*a)) (Set.mem_univ (d*b))
    (mul_pos hd ha).ne' (mul_pos hd hb).ne'
    (mul_lt_mul_of_pos_left (lt_of_le_of_ne hab hne) hd)
  rw [exp_zero, sub_zero, sub_zero, endpoint_rescale ea, endpoint_rescale eb,
    add_comm (d*b) (d*a)] at hi
  rw [mul_comm d a, mul_comm d b, mul_div_mul_left _ _ ha.ne',
    mul_div_mul_left _ _ hb.ne'] at hi
  exact lt_irrefl _ hi

/-- The strict inequality q(1+x)<1 for q=exp(-x), x>0, is used twice. -/
theorem tangent_gap {x : ℝ} (hx : 0 < x) :
    exp (-x) * (x+1) < 1 := by
  rw [exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one]
  exact add_one_lt_exp hx.ne'

/-- The total weight estimate is impossible for the two-point law. -/
theorem two_point_deficit {d a : ℝ} (hd : 0 < d) (ha : 0 < a)
    (ea : a = exp (-(d*a)) * (1 - exp (-(d*a)))) :
    2*a + exp (-(d*a))^2 + d*a^2 < 1 := by
  let q := exp (-(d*a))
  have hq : 0 < 1 - q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hd ha)))
  have ht : q * (d*a + 1) < 1 := tangent_gap (mul_pos hd ha)
  change a = q * (1-q) at ea
  have hquad : d*q^2 < 1 := by
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [ea] at ht
    linarith only [ht]
  change 2*a + q^2 + d*a^2 < 1
  rw [ea]
  linarith only [mul_pos (pow_pos hq 2) (sub_pos.mpr hquad)]

/-- Once mass at infinity is ruled out, the atom at zero of U is
strictly smaller than 1/d. This does not need uniqueness of the atom. -/
theorem subcritical_atom {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (eb : b = 1 - exp (-(d*b))) :
    exp (-(d*b)) < 1 / d := by
  have ht := tangent_gap (mul_pos hd hb)
  rw [lt_div_iff₀ hd]
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith only [ht, eb]

/-! ### Deterministic ingredients of the root balance argument -/

/-- The probability factor in Poisson marked-child selection, for N=k+1. -/
theorem poisson_mark (d : ℝ) (k : ℕ) :
    (k+1 : ℝ) * (exp (-d) * d^(k+1) / (Nat.factorial (k+1) : ℝ)) =
      d * (exp (-d) * d^k / (Nat.factorial k : ℝ)) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- An ordinary or pair edge belongs to one of three classes. -/
theorem endpoint_cover {n : ℕ} (x y w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    ∑ i, w i ≤ (∑ i, if x i ≤ 1 then w i else 0) +
      (∑ i, if y i ≤ 1 then w i else 0) +
      (∑ i, if x i > 1 ∧ y i > 1 then (1:ℝ) else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x i ≤ 1
  · by_cases hy : y i ≤ 1 <;> simp [hx, hy, not_lt.mpr hx, hw i]
  · by_cases hy : y i ≤ 1
    · simp [hx, hy, not_lt.mpr hy]
    · simpa [hx, hy, lt_of_not_ge hx, lt_of_not_ge hy] using hw' i

/-- Pathwise bound on unused weight plus weights with small far endpoint.
Here z is the root message, β the squared edge coefficient. -/
theorem small_neighbors {n : ℕ} {η z : ℝ} (hη : 0 ≤ η)
    (β y w : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ i, w i = β i * z * y i) (hz : 0 ≤ z)
    (hbal : η*z + ∑ i, w i = 1) :
    η*z + (∑ i, if y i ≤ 1 then w i else 0) ≤
      (if z > 1 then 1 else 0) + η + ∑ i, if y i ≤ 1 then β i * y i else 0 := by
  by_cases h : z > 1
  · rw [if_pos h]
    have sub : (∑ i, if y i ≤ 1 then w i else 0) ≤ ∑ i, w i := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_rfl
      · rw [hw]
        exact mul_nonneg (mul_nonneg (hβ i) hz) (hy i)
    have nn : 0 ≤ ∑ i, if y i ≤ 1 then β i * y i else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact le_rfl | exact mul_nonneg (hβ i) (hy i)
    linarith only [sub, nn, hbal, hη]
  · rw [if_neg h, zero_add]
    refine add_le_add (mul_le_of_le_one_right hη (le_of_not_gt h)) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [hw]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hβ i) (le_of_not_gt h)) (hy i)
    · exact le_rfl

/-- Scalar consequences of averaging the two preceding inequalities.
The four functions are P(Xη>1), P(Uη<1), and the two truncated first
moments of 1/Vη and Xη.  The equality of the two small-endpoint
expectations is the exchangeability input from marked-child selection. -/
structure RootLaw (d s : ℝ) where
  cdf : ℝ → ℝ → ℝ
  largeX : ℝ → ℝ
  smallU : ℝ → ℝ
  truncInv : ℝ → ℝ
  truncX : ℝ → ℝ
  monotone : ∀ η, 0 < η → Monotone (cdf η)
  balance : ∀ η, 0 < η →
    ∃ unused total near far both : ℝ,
      0 ≤ unused ∧ unused + total = 1 ∧ total ≤ near + far + both ∧
      near = far ∧ both = smallU η ^ 2 + d * largeX η ^ 2 ∧
      unused + far ≤ largeX η + η + s * truncInv η + d * truncX η

/-- The finite-η inequality before passage to a two-point limit. -/
theorem weight_bound {d s : ℝ} (R : RootLaw d s) {η : ℝ} (hη : 0 < η) :
    1 ≤ 2 * (R.largeX η + η + s * R.truncInv η + d * R.truncX η) +
        R.smallU η ^ 2 + d * R.largeX η ^ 2 := by
  obtain ⟨u, w, x, y, z, hu, hbal, hcover, hsym, hcount, hsmall⟩ := R.balance η hη
  linarith only [hu, hbal, hcover, hsym, hcount, hsmall]


/-! ### Subsequence argument -/

/-- Probabilistic inputs after passing to one convergent subsequence.
The endpoint identities come from independent compound Poisson sums.
The convergence at threshold one is needed only for a two-point law.
G is the CDF of the limiting U. The final clause is the closed-interval
Portmanteau upper bound, stated using an arbitrary strict upper bound. -/
structure LimitLaw {d s : ℝ} (R : RootLaw d s) (η : ℕ → ℝ) where
  a : ℝ
  b : ℝ
  G : ℝ → ℝ
  ha : 0 ≤ a
  hab : a ≤ b
  hb : 0 < b
  mass_inf : a = exp (-(d*b)) * (1 - exp (-(d*a)))
  mass_pos : b = exp (-(d*a)) * (1 - exp (-(d*b)))
  two : a = b →
    Tendsto (fun n => R.largeX (η n)) atTop (𝓝 a) ∧
    Tendsto (fun n => R.smallU (η n)) atTop (𝓝 (exp (-(d*a)))) ∧
    Tendsto (fun n => R.truncInv (η n)) atTop (𝓝 0) ∧
    Tendsto (fun n => R.truncX (η n)) atTop (𝓝 0)
  right : Tendsto G (𝓝[>] 0) (𝓝 (exp (-(d*b))))
  closed : ∀ ε c, 0 < ε → G ε < c → ∀ᶠ n in atTop, R.cdf (η n) ε < c

/-- The analytic contradiction uses limits of bounded quantities only. -/
theorem no_mass_at_infinity {d s : ℝ} (hd : 0 < d)
    {R : RootLaw d s} {η : ℕ → ℝ} (hpos : ∀ n, 0 < η n)
    (hzero : Tendsto η atTop (𝓝 0)) (L : LimitLaw R η) :
    L.a = 0 := by
  by_contra hne
  have ha := lt_of_le_of_ne L.ha (Ne.symm hne)
  have hab := two_point hd ha L.hab L.mass_inf L.mass_pos
  obtain ⟨hx, hu, hti, htx⟩ := L.two hab
  have hlim := (((((hx.add hzero).add (hti.const_mul s)).add
    (htx.const_mul d)).const_mul 2).add (hu.pow 2)).add ((hx.pow 2).const_mul d)
  have hle := ge_of_tendsto hlim (Eventually.of_forall (fun n => weight_bound R (hpos n)))
  simp only [mul_zero, add_zero] at hle
  have ea := L.mass_inf
  rw [← hab] at ea
  exact (not_lt.mpr hle) (two_point_deficit hd ha ea)

/-- The limiting zero atom for the sum U satisfies the strict bound. -/
theorem atom_bound {d s : ℝ} (hd : 0 < d)
    {R : RootLaw d s} {η : ℕ → ℝ} (hpos : ∀ n, 0 < η n)
    (hzero : Tendsto η atTop (𝓝 0)) (L : LimitLaw R η) :
    exp (-(d*L.b)) < 1 / d := by
  have eb := L.mass_pos
  rw [no_mass_at_infinity hd hpos hzero L, mul_zero, neg_zero, exp_zero, one_mul] at eb
  exact subcritical_atom hd L.hb eb

/-- Every sequence ηₙ → 0 has a subsequence to which the probabilistic
inputs apply. No uniformity in the atom is built into this hypothesis. -/
def Extracts {d s : ℝ} (R : RootLaw d s) : Prop :=
  ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (LimitLaw R (η ∘ φ))

/-- A diagonal argument avoids having to prove uniqueness of the nonzero
fixed point b. When uniformity fails, take the lower thresholds for the
probabilities to increase to 1/d along the same sequence. -/
theorem uniform_small_ball {d s : ℝ} (hd : 0 < d) (R : RootLaw d s) (hc : Extracts R) :
    ∃ δ η₀ c : ℝ, 0 < δ ∧ 0 < η₀ ∧ 0 < c ∧ d*c < 1 ∧
      ∀ η, 0 < η → η < η₀ → R.cdf η δ ≤ c := by
  by_contra h
  push_neg at h
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hup : ∀ n, 0 < u n := fun n => by unfold u; positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c (n : ℕ) := 1 / (d + u n)
  have hcp : ∀ n, 0 < c n := fun n => one_div_pos.mpr (add_pos hd (hup n))
  have hcl : ∀ n, d * c n < 1 := by
    intro n
    unfold c
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (add_pos hd (hup n)), one_mul]
    exact lt_add_of_pos_right _ (hup n)
  have hct : Tendsto c atTop (𝓝 (1/d)) := by
    have hdu : Tendsto (fun n => d + u n) atTop (𝓝 d) := by
      simpa only [add_zero] using hu.const_add d
    exact tendsto_const_nhds.div hdu hd.ne'
  choose η hp hl hb using fun n => h (u n) (u n) (c n) (hup n) (hup n) (hcp n) (hcl n)
  have hz : Tendsto η atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu (fun n => (hp n).le) (fun n => (hl n).le)
  obtain ⟨φ, hφ, ⟨L⟩⟩ := hc η hp hz
  have hq := atom_bound hd (fun n => hp (φ n)) (hz.comp hφ.tendsto_atTop) L
  obtain ⟨v, hv, hvd⟩ := exists_between hq
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ L.G ε < v :=
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      (L.right.eventually_lt_const hv)
  obtain ⟨ε, he, hg⟩ := hε.exists
  have hclosed := L.closed ε v he hg
  have hcut := (hu.comp hφ.tendsto_atTop).eventually_lt_const he
  have hlow := (hct.comp hφ.tendsto_atTop).eventually_const_lt hvd
  obtain ⟨n, hn, hn', hn''⟩ := (hclosed.and (hcut.and hlow)).exists
  have hmm := R.monotone (η (φ n)) (hp (φ n)) hn'.le
  exact lt_irrefl v (hn''.trans ((hb (φ n)).trans (hmm.trans_lt hn)))


/-! ### Absorbing the moment term -/

/-- Pointwise expectation estimates used in the argument. X, U and P denote
E[Xη^α], E[Uη^α] and E[pₒ^(-α)] respectively. These hypotheses contain no
uniform moment bound and hold at each fixed η and exponent separately. -/
structure MomentInputs {d s : ℝ} (R : RootLaw d s)
    (X U P : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ η α, 0 < η → 0 < α → α < 1 → 0 ≤ U η α
  split : ∀ η α δ, 0 < η → 0 < α → α < 1 → 0 < δ →
    X η α ≤ δ ^ (-α) + R.cdf η δ * s ^ (-α) * U η α
  subadd : ∀ η α, 0 < η → 0 < α → α < 1 →
    U η α ≤ η ^ α + d * X η α
  pair : ∀ η α, 0 < η → 0 < α → α < 1 →
    P η α ≤ 1 + s ^ (-α) * (U η α)^2

/-- Pick a positive exponent using strict slack at α=0. -/
theorem choose_exponent {d c s : ℝ} (hs : 0 < s) (hc : d*c < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ d*c*s^(-α) < 1 := by
  have ht : Tendsto (fun α : ℝ => d*c*s^(-α)) (𝓝[>] 0) (𝓝 (d*c)) := by
    have h : Continuous (fun α : ℝ => d*c*s^(-α)) :=
      continuous_const.mul ((continuous_const_rpow hs.ne').comp continuous_id.neg)
    simpa only [neg_zero, rpow_zero, mul_one] using
      ((h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α := self_mem_nhdsWithin
  have hlt : ∀ᶠ α : ℝ in 𝓝[>] 0, α < 1 :=
    (show Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const
      zero_lt_one
  exact (hp.and (hlt.and (ht.eventually_lt_const hc))).exists

/-- Explicit bound, including the sign check before division. -/
theorem absorb {d s c δ η α x u : ℝ} (hs : 0 < s) (hc : 0 < c) (hη : 0 < η)
    (hη' : η < 1) (hα : 0 < α) (hslack : d*c*s^(-α) < 1)
    (hsplit : x ≤ δ^(-α) + c*s^(-α)*u)
    (hsub : u ≤ η^α + d*x) :
    x ≤ (δ^(-α) + c*s^(-α)) / (1 - d*c*s^(-α)) := by
  have hsub' : u ≤ 1 + d*x :=
    hsub.trans (add_le_add_left (rpow_le_one hη.le hη'.le hα.le) _)
  have hc' : 0 ≤ c*s^(-α) := mul_nonneg hc.le (rpow_pos_of_pos hs _).le
  apply (le_div_iff₀ (sub_pos.mpr hslack)).mpr
  linarith only [hsplit, mul_le_mul_of_nonneg_left hsub' hc']

/-- Conditional version of the small positive moment lemma.
No choice of α or moment constant is made part of the input. -/
theorem uniform_bounds {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    {R : RootLaw d s} (hc : Extracts R)
    {X U P : ℝ → ℝ → ℝ} (h : MomentInputs R X U P) :
    ∃ α η₀ B : ℝ, 0 < α ∧ α < 1 ∧ 0 < η₀ ∧ 0 < B ∧
      ∀ η : ℝ, 0 < η → η < η₀ → X η α ≤ B ∧ P η α ≤ B := by
  obtain ⟨δ, ρ, c, hδ, hρ, hc0, hdc, hball⟩ := uniform_small_ball hd R hc
  obtain ⟨α, hα, hα', hslack⟩ := choose_exponent hs hdc
  let K := (δ^(-α) + c*s^(-α)) / (1 - d*c*s^(-α))
  let J := 1 + s^(-α) * (1 + d*K)^2
  have hK : 0 < K := div_pos
    (add_pos (rpow_pos_of_pos hδ _) (mul_pos hc0 (rpow_pos_of_pos hs _))) (sub_pos.mpr hslack)
  refine ⟨α, min ρ 1, max K J, hα, hα', lt_min hρ zero_lt_one,
    hK.trans_le (le_max_left _ _), ?_⟩
  intro η hη hsmall
  obtain ⟨hηρ, hη'⟩ := lt_min_iff.mp hsmall
  have hu := h.nonneg η α hη hα hα'
  have hsub := h.subadd η α hη hα hα'
  have hx : X η α ≤ K := by
    refine absorb hs hc0 hη hη' hα hslack ?_ hsub
    refine (h.split η α δ hη hα hα' hδ).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hball η hη hηρ) (rpow_pos_of_pos hs _).le) hu)
  have hu' : U η α ≤ 1 + d*K := hsub.trans
    (add_le_add (rpow_le_one hη.le hη'.le hα.le) (mul_le_mul_of_nonneg_left hx hd.le))
  have hp : P η α ≤ J := by
    refine (h.pair η α hη hα hα').trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu hu' 2) (rpow_pos_of_pos hs _).le)
  exact ⟨hx.trans (le_max_left _ _), hp.trans (le_max_right _ _)⟩


/-! ### Recovering the moment inequalities from random variables

Only the first moment of the count, independence of each mark from the
count, and the individual mark laws are needed for this part. In
particular, the marked-sum expectation is not assumed.
-/

open MeasureTheory ProbabilityTheory
noncomputable section

/-- One fixed η. The variables N and Y realize the sum defining U.
The lower bound U ≥ η is a consequence, not a separate input. -/
structure Samples (d s η : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [probability : IsProbabilityMeasure P]
  U : Ω → ℝ
  V : Ω → ℝ
  measU : Measurable U
  measV : Measurable V
  nonnegU : ∀ ω, 0 ≤ U ω
  nonnegV : ∀ ω, 0 ≤ V ω
  independent : IndepFun U V P
  same : IdentDistrib U V P P
  N : Ω → ℕ
  Y : ℕ → Ω → ℝ
  measN : Measurable N
  count_int : Integrable (fun ω => (N ω : ℝ)) P
  count_mean : (∫ ω, (N ω : ℝ) ∂P) = d
  mark_nonneg : ∀ i ω, 0 ≤ Y i ω
  mark_indep : ∀ i, IndepFun N (Y i) P
  mark_law : ∀ i, IdentDistrib (fun ω => V ω / (s + U ω * V ω)) (Y i) P P
  sum_U : ∀ ω, U ω = η + ∑ i ∈ Finset.range (N ω), Y i ω

attribute [instance] Samples.space Samples.probability

/-- Entries beyond the random count are omitted, never resampled. -/
theorem truncated_sum (n k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range k, (if i < n then (1:ℝ) else 0) * f i) =
      ∑ i ∈ Finset.range (min k n), f i := by
  have h : (Finset.range k).filter (fun i => i < n) = Finset.range (min k n) := by
    ext i
    simp [lt_min_iff]
  rw [← h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem count_cutoff (n k : ℕ) :
    (∑ i ∈ Finset.range k, if i < n then (1:ℝ) else 0) ≤ (n : ℝ) := by
  have h := truncated_sum n k (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [h]
  exact Nat.cast_le.mpr (min_le_right _ _)

theorem sum_subadd {η α : ℝ} (hη : 0 ≤ η) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (η + ∑ i ∈ Finset.range n, f i)^α ≤ η^α + ∑ i ∈ Finset.range n, (f i)^α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← add_assoc]
    have hsum := Finset.sum_nonneg (s := Finset.range n) (fun i _ => hf i)
    exact (rpow_add_le_add_rpow (add_nonneg hη hsum) (hf n) hα hα').trans
      (add_le_add_left ih _)

namespace Samples

variable {d s η α δ : ℝ} (S : Samples d s η)

def X (ω : S.Ω) : ℝ := S.V ω / (s + S.U ω * S.V ω)
def pair (ω : S.Ω) : ℝ := s / (s + S.U ω * S.V ω)
def cdf (δ : ℝ) : ℝ := S.P.real {ω | S.U ω ≤ δ}
def xMoment (α : ℝ) : ℝ := ∫ ω, S.X ω ^ α ∂S.P
def uMoment (α : ℝ) : ℝ := ∫ ω, S.U ω ^ α ∂S.P
def pairMoment (α : ℝ) : ℝ := ∫ ω, S.pair ω ^ (-α) ∂S.P

theorem u_lower (ω : S.Ω) : η ≤ S.U ω := by
  rw [S.sum_U]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => S.mark_nonneg i ω))

theorem x_nonneg (hs : 0 < s) (ω : S.Ω) : 0 ≤ S.X ω :=
  div_nonneg (S.nonnegV ω) (add_nonneg hs.le (mul_nonneg (S.nonnegU ω) (S.nonnegV ω)))

theorem x_bound (hs : 0 < s) (hδ : 0 < δ) (ω : S.Ω) (h : δ ≤ S.U ω) :
    S.X ω ≤ 1 / δ := by
  have hu := S.nonnegU ω
  have hv := S.nonnegV ω
  apply (div_le_div_iff₀ (show 0 < s + S.U ω * S.V ω by positivity) hδ).mpr
  linarith only [hs, mul_le_mul_of_nonneg_left h hv]

theorem x_int (hs : 0 < s) (hη : 0 < η) (hα : 0 < α) :
    Integrable (fun ω => S.X ω ^ α) S.P := by
  have hm : Measurable S.X := S.measV.div (measurable_const.add (S.measU.mul S.measV))
  apply (integrable_const ((1 / η)^α)).mono' (hm.pow_const α).aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (S.x_nonneg hs ω) _)]
    exact rpow_le_rpow (S.x_nonneg hs ω) (S.x_bound hs hη ω (S.u_lower ω)) hα.le

/-- A mark has the distribution of the root message; independence from
the count factors each term in the truncated sum. -/
theorem truncated_expectation (hs : 0 < s) (hη : 0 < η) (hα : 0 < α)
    (k : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range k, (if i < S.N ω then (1:ℝ) else 0) *
        S.Y i ω ^ α ∂S.P) ≤ d * S.xMoment α := by
  let I (i : ℕ) (n : ℕ) : ℝ := if i < n then 1 else 0
  have hi (i : ℕ) : Integrable (I i ∘ S.N) S.P := by
    have h := (integrable_const (μ := S.P) (1:ℝ)).indicator
      (measurableSet_lt (measurable_const (a := i)) S.measN)
    convert h using 1
    ext ω
    simp [Set.indicator, I]
  have hy (i : ℕ) := (S.mark_law i).comp ((measurable_id (α := ℝ)).pow_const α)
  have hyi i := (hy i).integrable_snd (S.x_int hs hη hα)
  have hind (i : ℕ) := (S.mark_indep i).comp (measurable_of_countable (I i))
    ((measurable_id (α := ℝ)).pow_const α)
  have hcount : (∫ ω, ∑ i ∈ Finset.range k, I i (S.N ω) ∂S.P) ≤ d := by
    refine le_trans ?_ S.count_mean.le
    exact integral_mono (integrable_finsetSum (Finset.range k) (fun i _ => hi i)) S.count_int
      (fun ω => count_cutoff (S.N ω) k)
  have hnon : 0 ≤ S.xMoment α :=
    integral_nonneg (fun ω => rpow_nonneg (S.x_nonneg hs ω) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcount hnon)
  rw [integral_finsetSum (Finset.range k)
      (f := fun i ω => (if i < S.N ω then (1:ℝ) else 0) * S.Y i ω ^ α)
      (fun i _ => (hind i).integrable_mul (hi i) (hyi i)),
    integral_finsetSum (Finset.range k) (f := fun i ω => I i (S.N ω)) (fun i _ => hi i),
    Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
  refine ((hind i).integral_fun_mul_eq_mul_integral (hi i).aestronglyMeasurable (hyi i).aestronglyMeasurable).trans ?_
  exact congrArg (fun z => (∫ ω, I i (S.N ω) ∂S.P) * z) (hy i).integral_eq.symm

/-- The domination here may depend on η. It is used at fixed η only.
Passing k to infinity restores the entire Poisson sum. -/
theorem marked_sum (hs : 0 < s) (hη : 0 < η) (hα : 0 < α) :
    Integrable (fun ω => ∑ i ∈ Finset.range (S.N ω), S.Y i ω ^ α) S.P ∧
    (∫ ω, ∑ i ∈ Finset.range (S.N ω), S.Y i ω ^ α ∂S.P) ≤ d * S.xMoment α := by
  let F (k : ℕ) (ω : S.Ω) := ∑ i ∈ Finset.range k,
    (if i < S.N ω then (1:ℝ) else 0) * S.Y i ω ^ α
  let G (ω : S.Ω) := ∑ i ∈ Finset.range (S.N ω), S.Y i ω ^ α
  have hm : ∀ k, AEStronglyMeasurable (F k) S.P := by
    intro k
    apply Integrable.aestronglyMeasurable
    refine integrable_finsetSum (Finset.range k)
      (f := fun i ω => (if i < S.N ω then (1:ℝ) else 0) * S.Y i ω ^ α) (fun i _ => ?_)
    have hi := ((S.mark_law i).comp ((measurable_id (α := ℝ)).pow_const α)).integrable_snd
      (S.x_int hs hη hα)
    have h := hi.indicator (measurableSet_lt (measurable_const (a := i)) S.measN)
    convert h using 1
    ext ω
    simp [Set.indicator, ite_mul]
  have hlim : ∀ᵐ ω ∂S.P, Tendsto (fun k => F k ω) atTop (𝓝 (G ω)) := by
    refine ae_of_all _ fun ω => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (S.N ω)] with k hk
    exact (truncated_sum (S.N ω) k (fun i => S.Y i ω ^ α)).trans (by
      rw [min_eq_right hk])
  have hy : ∀ᵐ ω ∂S.P, ∀ i, S.Y i ω ≤ 1/η := by
    refine ae_all_iff.mpr fun i => (S.mark_law i).ae_snd (p := fun x => x ≤ 1/η)
      measurableSet_Iic (ae_of_all _ fun ω => S.x_bound hs hη ω (S.u_lower ω))
  let bound (ω : S.Ω) := (S.N ω : ℝ) * (1/η)^α
  have hi : Integrable bound S.P := S.count_int.mul_const _
  have hb (k : ℕ) : ∀ᵐ ω ∂S.P, ‖F k ω‖ ≤ bound ω := by
    filter_upwards [hy] with ω hω
    have hnn (i : ℕ) := rpow_nonneg (S.mark_nonneg i ω) α
    unfold F bound
    rw [truncated_sum (S.N ω) k (fun i => S.Y i ω ^ α), Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hnn i)]
    refine (Finset.sum_le_card_nsmul _ _ ((1/η)^α) (fun i _ =>
      rpow_le_rpow (S.mark_nonneg i ω) (hω i) hα.le)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)
  constructor
  · apply hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hlim)
    filter_upwards [ae_all_iff.mpr hb, hlim] with ω hω hw
    exact le_of_tendsto hw.norm (Eventually.of_forall hω)
  · exact le_of_tendsto (tendsto_integral_of_dominated_convergence bound hm hi hb hlim)
      (Eventually.of_forall (S.truncated_expectation hs hη hα))

theorem u_bound (hs : 0 < s) (hη : 0 < η) (hα : 0 < α) (hα' : α < 1) :
    Integrable (fun ω => S.U ω ^ α) S.P ∧
    S.uMoment α ≤ η^α + d * S.xMoment α := by
  obtain ⟨hI, hle⟩ := S.marked_sum hs hη hα
  have hb (ω : S.Ω) : S.U ω ^ α ≤ η^α + ∑ i ∈ Finset.range (S.N ω), S.Y i ω ^ α := by
    rw [S.sum_U]
    exact sum_subadd hη.le hα.le hα'.le _ (fun i => S.mark_nonneg i ω) _
  have hi := (integrable_const (η^α)).add hI
  have h : Integrable (fun ω => S.U ω ^ α) S.P := by
    apply hi.mono' (S.measU.pow_const α).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (S.nonnegU ω) α)]
      exact hb ω
  refine ⟨h, (integral_mono h hi hb).trans ?_⟩
  simp only [Pi.add_apply, integral_add (integrable_const _) hI, integral_const,
    probReal_univ, one_smul]
  exact add_le_add le_rfl hle

/-- The splitting event only involves U, so the integral of the product
with V^α factors by independence. -/
theorem split_bound (hs : 0 < s) (hη : 0 < η) (hα : 0 < α) (hα' : α < 1)
    (hδ : 0 < δ) :
    S.xMoment α ≤ δ^(-α) + S.cdf δ * s^(-α) * S.uMoment α := by
  let I := (Set.Iic δ).indicator (fun _ => (1:ℝ))
  have hI : Measurable I := measurable_const.indicator measurableSet_Iic
  have hI' : I ∘ S.U = ({ω | S.U ω ≤ δ} : Set S.Ω).indicator 1 := by
    ext ω
    simp [I, Set.indicator]
  have hIint : Integrable (I ∘ S.U) S.P := by
    rw [hI']
    exact (integrable_const (1:ℝ)).indicator (measurableSet_le S.measU measurable_const)
  have hc : (∫ ω, (I ∘ S.U) ω ∂S.P) = S.cdf δ := by
    rw [hI']
    exact integral_indicator_one (measurableSet_le S.measU measurable_const)
  have same := S.same.comp ((measurable_id (α := ℝ)).pow_const α)
  have hv := same.integrable_snd (S.u_bound hs hη hα hα').1
  have hInd := S.independent.comp hI ((measurable_id (α := ℝ)).pow_const α)
  have hi := hInd.integrable_mul hIint hv
  have hb (ω : S.Ω) :
      S.X ω ^ α ≤ δ^(-α) + s^(-α) * (I (S.U ω) * (S.V ω)^α) := by
    by_cases hu : S.U ω ≤ δ
    · simp only [I, Set.indicator_of_mem (show S.U ω ∈ Set.Iic δ from hu), one_mul]
      have hdiv : S.X ω ≤ S.V ω / s := by
        exact div_le_div_of_nonneg_left (S.nonnegV ω) hs
          (le_add_of_nonneg_right (mul_nonneg (S.nonnegU ω) (S.nonnegV ω)))
      refine (rpow_le_rpow (S.x_nonneg hs ω) hdiv hα.le).trans ?_
      rw [div_rpow (S.nonnegV ω) hs.le, rpow_neg hs.le, div_eq_mul_inv, mul_comm]
      exact le_add_of_nonneg_left (rpow_pos_of_pos hδ _).le
    · simp only [I, Set.indicator_of_notMem (show S.U ω ∉ Set.Iic δ from hu),
        zero_mul, mul_zero, add_zero]
      rw [rpow_neg hδ.le, ← inv_rpow hδ.le, ← one_div]
      exact rpow_le_rpow (S.x_nonneg hs ω) (S.x_bound hs hδ ω (le_of_not_ge hu)) hα.le
  refine (integral_mono (S.x_int hs hη hα)
    ((integrable_const (δ^(-α))).add (hi.const_mul (s^(-α)))) hb).trans ?_
  simp only [Pi.add_apply, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hInd.integral_mul_eq_mul_integral hIint.aestronglyMeasurable hv.aestronglyMeasurable, hc, ← same.integral_eq]
  change δ^(-α) + s^(-α) * (S.cdf δ * S.uMoment α) ≤ _
  exact le_of_eq (by ring)

/-- Negative moments of the pair weight are controlled by positive
moments of U. Integrability is verified before the integral comparison. -/
theorem pair_bound (hs : 0 < s) (hη : 0 < η) (hα : 0 < α) (hα' : α < 1) :
    Integrable (fun ω => S.pair ω ^ (-α)) S.P ∧
    S.pairMoment α ≤ 1 + s^(-α) * (S.uMoment α)^2 := by
  have hu := (S.u_bound hs hη hα hα').1
  have same := S.same.comp ((measurable_id (α := ℝ)).pow_const α)
  have hv := same.integrable_snd hu
  have hInd := S.independent.comp ((measurable_id (α := ℝ)).pow_const α)
    ((measurable_id (α := ℝ)).pow_const α)
  have hi := hInd.integrable_mul hu hv
  have hprod (ω : S.Ω) := mul_nonneg (S.nonnegU ω) (S.nonnegV ω)
  have hpair (ω : S.Ω) : 0 ≤ S.pair ω := div_nonneg hs.le (add_nonneg hs.le (hprod ω))
  have hb (ω : S.Ω) :
      S.pair ω ^ (-α) ≤ 1 + s^(-α) * ((S.U ω)^α * (S.V ω)^α) := by
    have h : (S.pair ω)⁻¹ = 1 + S.U ω * S.V ω / s := by
      unfold pair
      rw [inv_div, add_div, div_self hs.ne']
    rw [rpow_neg (hpair ω), ← inv_rpow (hpair ω), h]
    refine (rpow_add_le_add_rpow zero_le_one (div_nonneg (hprod ω) hs.le)
      hα.le hα'.le).trans ?_
    rw [one_rpow, div_rpow (hprod ω) hs.le, mul_rpow (S.nonnegU ω) (S.nonnegV ω),
      rpow_neg hs.le, div_eq_mul_inv, mul_comm]
  have hmaj := (integrable_const (1:ℝ)).add (hi.const_mul (s^(-α)))
  have hp : Integrable (fun ω => S.pair ω ^ (-α)) S.P := by
    have hm : Measurable S.pair :=
      measurable_const.div (measurable_const.add (S.measU.mul S.measV))
    apply hmaj.mono' (hm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hpair ω) _)]
      exact hb ω
  refine ⟨hp, (integral_mono hp hmaj hb).trans ?_⟩
  simp only [Pi.add_apply, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hInd.integral_mul_eq_mul_integral hu.aestronglyMeasurable hv.aestronglyMeasurable, ← same.integral_eq, sq]
  exact le_rfl


end Samples
end


/-- Uniform bounds on actual integrals. The only connection needed here
between Samples and the subsequence hypotheses is that they describe the
same CDF. The variables need not live on a common probability space. -/
theorem uniform_bounds_integrals {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    {R : RootLaw d s} (hc : Extracts R)
    (S : ∀ η : ℝ, 0 < η → Samples d s η)
    (hCDF : ∀ η (hη : 0 < η) δ, R.cdf η δ = (S η hη).cdf δ) :
    ∃ α η₀ B : ℝ, 0 < α ∧ α < 1 ∧ 0 < η₀ ∧ 0 < B ∧
      ∀ η : ℝ, ∀ hη : 0 < η, η < η₀ →
        (S η hη).xMoment α ≤ B ∧ (S η hη).pairMoment α ≤ B := by
  let X (η α : ℝ) := if hη : 0 < η then (S η hη).xMoment α else 0
  let U (η α : ℝ) := if hη : 0 < η then (S η hη).uMoment α else 0
  let P (η α : ℝ) := if hη : 0 < η then (S η hη).pairMoment α else 0
  have hinputs : MomentInputs R X U P := by
    constructor
    · intro η α hη _ _
      simp only [U, dif_pos hη, Samples.uMoment]
      exact integral_nonneg (fun ω => rpow_nonneg ((S η hη).nonnegU ω) _)
    · intro η α δ hη hα hα' hδ
      simp only [U, X, dif_pos hη, hCDF η hη δ]
      exact (S η hη).split_bound hs hη hα hα' hδ
    · intro η α hη hα hα'
      simp only [U, X, dif_pos hη]
      exact ((S η hη).u_bound hs hη hα hα').2
    · intro η α hη hα hα'
      simp only [U, P, dif_pos hη]
      exact ((S η hη).pair_bound hs hη hα hα').2
  obtain ⟨α, η₀, B, hα, hα', h₀, hB, h⟩ := uniform_bounds hd hs hc hinputs
  refine ⟨α, η₀, B, hα, hα', h₀, hB, ?_⟩
  intro η hη hsmall
  simpa only [X, P, dif_pos hη] using h η hη hsmall


end SpectralEdge.Moment

