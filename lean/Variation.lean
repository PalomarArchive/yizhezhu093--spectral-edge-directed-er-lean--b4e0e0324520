module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
## Section 6.5: the entropy cost and the strict comparison

The loss is estimated coordinate by coordinate, then integrated. The proof uses
only a bound on one negative moment at the *smaller* radius. We do not assume
an estimate on the variational loss or the strict growth of the limiting CDF.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Variation
open Real MeasureTheory Filter Topology

def H (x : ℝ) := (1-x)*log (1-x) - x*log x
def slope (x : ℝ) := -2 - log (x*(1-x))
def remainder (x y : ℝ) := H x + slope x * (y-x) - H y
def D (x y : ℝ) := y * log (y/x) - (y-x)
def raised (p t : ℝ) := p+t*(1-p)

variable {p t x y α : ℝ}

lemma D_nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ D x y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [log_div hx.ne' hy.ne', mul_sub y (x/y), mul_div_cancel₀ _ hy.ne'] at h
  unfold D
  rw [log_div hy.ne' hx.ne']
  linarith

lemma edge_remainder (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    remainder x y = D x y - D (1-x) (1-y) := by
  unfold remainder H slope D
  rw [log_mul hx.ne' (sub_pos.mpr hx').ne', log_div hy.ne' hx.ne',
    log_div (sub_pos.mpr hy').ne' (sub_pos.mpr hx').ne']
  ring

lemma shrink_cost (hx : 0 < x) (ht' : t < 1) :
    D x ((1-t)*x) ≤ x * t^2 := by
  have h := log_le_sub_one_of_pos (sub_pos.mpr ht')
  unfold D
  rw [mul_div_cancel_right₀ _ hx.ne']
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos (sub_pos.mpr ht') hx).le]

lemma edge_shrink_cost (hx : 0 < x) (hx' : x < 1) (ht : 0 < t) (ht' : t < 1) :
    remainder x ((1-t)*x) ≤ x * t^2 := by
  have hy := mul_pos (sub_pos.mpr ht') hx
  have hy' : (1-t)*x < 1 := by nlinarith
  rw [edge_remainder hx hx' hy hy']
  exact (sub_le_self _ (D_nonneg (sub_pos.mpr hx') (sub_pos.mpr hy'))).trans
    (shrink_cost hx ht')

lemma log_one_add {z : ℝ} (hz : 0 ≤ z) (hα : 0 < α) (hα' : α ≤ 1) :
    log (1 + z) ≤ z^α / α := by
  have h := rpow_add_le_add_rpow zero_le_one hz hα.le hα'
  rw [one_rpow] at h
  have k := log_le_sub_one_of_pos (rpow_pos_of_pos (show 0 < 1+z by linarith) α)
  rw [log_rpow (by linarith : 0 < 1+z)] at k
  exact (le_div_iff₀ hα).mpr (by linarith)

theorem raise_cost (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)
    (hα : 0 < α) (hα' : α ≤ 1) :
    remainder p (raised p t) ≤ (t * t^α / α) * p^(-α) := by
  set q := raised p t
  have hpq : p ≤ q := by unfold q raised; nlinarith
  have hq := hp.trans_le hpq
  have hq' : q < 1 := by unfold q raised; nlinarith
  have hlen : q-p ≤ t := by unfold q raised; nlinarith
  have hratio : q/p ≤ 1+t/p := (div_le_iff₀ hp).mpr (by
    rw [add_mul, div_mul_cancel₀ _ hp.ne']; linarith)
  have hl := log_le_log (div_pos hq hp) hratio
  have hlu := log_one_add (div_pos ht hp).le hα hα'
  have hl0 := log_nonneg ((one_le_div hp).mpr hpq)
  have hk := log_le_sub_one_of_pos (div_pos hq hp)
  have hk' := mul_le_mul_of_nonneg_left hk hp.le
  rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at hk'
  calc
    remainder p q ≤ D p q := by
      rw [edge_remainder hp hp' hq hq']
      exact sub_le_self _ (D_nonneg (sub_pos.mpr hp') (sub_pos.mpr hq'))
    _ ≤ (q-p)*log (q/p) := by unfold D; linarith
    _ ≤ t * ((t/p)^α / α) :=
      mul_le_mul hlen (hl.trans hlu) hl0 ht.le
    _ = _ := by rw [Real.div_rpow ht.le hp.le, rpow_neg hp.le]; ring

/-- The finite list consists of the ordinary edges incident to the outgoing
copy. The incoming unused coordinate is counted as well. -/
structure Weights where
  n : ℕ
  p : ℝ
  q : Fin n → ℝ
  m : ℝ
  m' : ℝ
  pp : 0 < p
  p1 : p < 1
  qp : ∀ i, 0 < q i
  q1 : ∀ i, q i < 1
  mp : 0 < m
  mp' : 0 < m'
  m1 : m' ≤ 1
  budget : p + (∑ i, q i) + m = 1

def loss (w : Weights) (t : ℝ) :=
  remainder w.p (raised w.p t) +
    (∑ i, remainder (w.q i) ((1-t)*w.q i)) +
    D w.m ((1-t)*w.m) + D w.m' ((1-t)*w.m')

theorem local_loss (w : Weights) (ht : 0 < t) (ht' : t < 1)
    (hα : 0 < α) (hα' : α ≤ 1) :
    loss w t ≤ 2*t^2 + (t*t^α/α)*w.p^(-α) := by
  have hq : (∑ i, remainder (w.q i) ((1-t)*w.q i)) ≤ (∑ i, w.q i) * t^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => edge_shrink_cost (w.qp i) (w.q1 i) ht ht'
  have hsum : (∑ i, w.q i) + w.m + w.m' ≤ 2 := by
    linarith only [w.budget, w.pp, w.m1]
  unfold loss
  linarith only [raise_cost w.pp w.p1 ht ht' hα hα', hq,
    shrink_cost w.mp ht', shrink_cost w.mp' ht',
    mul_le_mul_of_nonneg_right hsum (sq_nonneg t)]

/-- Expected loss, for an arbitrary probability space of local weights. -/
theorem mean_loss {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (W : Ω → Weights) (ht : 0 < t) (ht' : t < 1)
    (hα : 0 < α) (hα' : α ≤ 1) (hint : Integrable (fun ω => (W ω).p ^ (-α)) ν)
    (hl : Integrable (fun ω => loss (W ω) t) ν) :
    (∫ ω, loss (W ω) t ∂ν) ≤
      2*t^2 + (t*t^α/α)*(∫ ω, (W ω).p ^ (-α) ∂ν) := by
  have hk := hint.const_mul (t*t^α/α)
  have hc : Integrable (fun _ : Ω => 2*t^2) ν := integrable_const _
  have h := integral_mono hl (hc.add hk) (fun ω => local_loss (W ω) ht ht' hα hα')
  simp only [Pi.add_apply, integral_add hc hk, integral_const_mul,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact h

/-- At fixed η, an assignment has a radius-independent base objective and
mean pair weight. These define the full objective. -/
structure Problem where
  A : Type
  base : A → ℝ
  mean : A → ℝ

def Problem.J (P : Problem) (r : ℝ) (a : P.A) := P.base a + 2*log r*P.mean a

/-- The two extremality tests use the *same* feasible set. -/
theorem two_tests (P : Problem) (a b c : P.A) {r u : ℝ}
    (ha : P.J r b ≤ P.J r a) (hb : P.J u c ≤ P.J u b)
    (hc : P.mean c = raised (P.mean a) t) :
    2*(log u-log r)*t*(1-P.mean a) - (P.J r a - P.J r c) ≤
      2*(log u-log r)*(P.mean b-P.mean a) := by
  unfold Problem.J at *
  rw [hc] at hb ⊢
  unfold raised at *
  linarith only [ha, hb]

/-- The available prelimit inputs from the variational lemma: comparison
with two feasible competitors, the change of the pair mean, and the
stationary cancellation identifying the loss with the integral of local
remainders. No gain-versus-cost inequality is a field here. -/
structure Comparison (r u F G : ℝ) (M : ℝ → ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  W : Ω → Weights
  P : Problem
  a : P.A
  b : P.A
  trial : ℝ → P.A
  first : P.mean a = F
  second : P.mean b = G
  optimal₁ : P.J r b ≤ P.J r a
  optimal₂ : ∀ t : ℝ, 0 < t → t < 1/2 → P.J u (trial t) ≤ P.J u b
  change : ∀ t : ℝ, 0 < t → t < 1/2 → P.mean (trial t) = raised F t
  stationary : ∀ t : ℝ, 0 < t → t < 1/2 →
    P.J r a - P.J r (trial t) = ∫ ω, loss (W ω) t ∂ν
  loss_int : ∀ t : ℝ, 0 < t → t < 1/2 → Integrable (fun ω => loss (W ω) t) ν
  moment_int : ∀ α : ℝ, 0 < α → α < 1 → Integrable (fun ω => (W ω).p ^ (-α)) ν
  moment : ∀ α : ℝ, 0 < α → α < 1 → (∫ ω, (W ω).p ^ (-α) ∂ν) = M α

attribute [instance] Comparison.space Comparison.prob

theorem gain {r u F G B : ℝ} {M : ℝ → ℝ} (C : Comparison r u F G M)
    (ht : 0 < t) (ht' : t < 1/2) (hα : 0 < α) (hα' : α < 1)
    (hB : M α ≤ B) :
    t * (2*(log u-log r)*(1-F) - (2*t + t^α/α*B)) ≤
      2*(log u-log r)*(G-F) := by
  have h := two_tests C.P C.a C.b (C.trial t) C.optimal₁ (C.optimal₂ t ht ht')
    (by rw [C.first]; exact C.change t ht ht')
  rw [C.first, C.second, C.stationary t ht ht'] at h
  have hl := mean_loss C.W ht (by linarith) hα hα'.le (C.moment_int α hα hα')
    (C.loss_int t ht ht')
  rw [C.moment α hα hα'] at hl
  have hbound := mul_le_mul_of_nonneg_left hB (show 0 ≤ t*t^α/α by positivity)
  simp only [div_eq_mul_inv] at hbound hl ⊢
  linarith only [h, hl, hbound]

/-- Choose a single positive transfer before taking the limit. Its choice
is independent of η because the negative moment bound is uniform. -/
theorem strict_comparison {r u F G B ρ : ℝ} {f g : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hr : 0 < r) (hu : r < u) (hf : Tendsto f (𝓝[>] 0) (𝓝 F))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 G)) (htail : F < 1)
    (hc : ∀ η : ℝ, 0 < η → Comparison r u (f η) (g η) (M η))
    (hα : 0 < α) (ha : α < 1) (hρ : 0 < ρ)
    (hM : ∀ η : ℝ, 0 < η → η < ρ → M η α ≤ B) : F < G := by
  let L := 2*(log u - log r)
  have hL : 0 < L := mul_pos (by norm_num) (sub_pos.mpr (log_lt_log hr hu))
  have hlim : Tendsto (fun t : ℝ => 2*t + t^α/α*B) (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    have hi : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Real.zero_rpow hα.ne', mul_zero, zero_div, zero_mul, zero_add]
      using (hi.const_mul (2:ℝ)).add ((hp.div_const α).mul_const B)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hhalf : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨t, ht, ht', hcost⟩ :=
    (hpos.and (hhalf.and (hlim.eventually_lt_const (mul_pos hL (sub_pos.mpr htail))))).exists
  let K := 2*t + t^α/α*B
  have left : Tendsto (fun η => t*(L*(1-f η)-K)) (𝓝[>] 0) (𝓝 (t*(L*(1-F)-K))) :=
    (((tendsto_const_nhds.sub hf).const_mul L).sub_const K).const_mul t
  have right := (hg.sub hf).const_mul L
  have h : t*(L*(1-F)-K) ≤ L*(G-F) := by
    refine le_of_tendsto_of_tendsto left right ?_
    filter_upwards [hpos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with η hη hη'
    exact gain (hc η hη) ht ht' hα ha (hM η hη hη')
  have hprod := (mul_pos ht (sub_pos.mpr hcost)).trans_le h
  exact sub_pos.mp (pos_of_mul_pos_right hprod hL.le)

end SpectralEdge.Variation
end
