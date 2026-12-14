module

public import Bottom

/-!
## Downward drift of an integer window

This finite-space form of the random-walk estimate of Sah et al. uses
a decreasing sequence of good events. Its drift condition is stated
on intersections with each level of the walk, so level sets of
probability zero cause no division by zero. Conditioning on the entire
revealed history and then summing over histories gives this condition.

We work directly with a^(4X) rather than a^(4X)−1. At X=0 a successful
step stays at zero and costs exactly one unit of the exponential moment.
-/

@[expose] public section

namespace SpectralEdge.Bottom
open MeasureTheory Filter Topology Finset
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {N q t j : ℕ} {a : ℝ}
  {X : ℕ → Ω → ℕ} {G : ℕ → Set Ω}

/-- An upper bound on the probability of an upward step on every
active level. The auxiliary event G(t+1) discards paths that fail a
separate regularity condition. The time variable starts at zero. -/
def Down (P : Measure Ω) (a : ℝ) (X : ℕ → Ω → ℕ) (G : ℕ → Set Ω) (t j : ℕ) : Prop :=
  a^8 * P.real {ω | ω ∈ G (t+1) ∧ X t ω = j ∧ j-1 < X (t+1) ω} ≤
    P.real {ω | ω ∈ G t ∧ X t ω = j}

/-- The walk only needs a drift estimate close enough to the end of
the time interval relative to its height. -/
structure Walk (P : Measure Ω) (X : ℕ → Ω → ℕ) (G : ℕ → Set Ω)
    (N q : ℕ) (a : ℝ) : Prop where
  base : 2 ≤ a
  length : q ≤ N
  start : ∀ ω ∈ G 0, 4 * X 0 ω ≤ N + 1
  keep : ∀ t < q, G (t+1) ⊆ G t
  step : ∀ t < q, ∀ ω ∈ G (t+1), X (t+1) ω ≤ X t ω + 1
  down : ∀ t < q, ∀ j : ℕ, N-t ≤ 4*j+4 → Down P a X G t j

private def expWt (a : ℝ) (Y : Ω → ℕ) (E : Set Ω) : Ω → ℝ :=
  E.indicator (fun ω => a^(4*Y ω))

private def miss (N : ℕ) (X : ℕ → Ω → ℕ) (G : ℕ → Set Ω) (t : ℕ) : Set Ω :=
  {ω | ω ∈ G (t+1) ∧ N-t ≤ 4*X t ω + 4 ∧ X t ω - 1 < X (t+1) ω}

omit [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] in
private theorem wt_nonneg (ha : 0 ≤ a) (Y : Ω → ℕ) (E : Set Ω) (ω : Ω) :
    0 ≤ expWt a Y E ω :=
  Set.indicator_nonneg (fun _ _ => pow_nonneg ha _) _

private theorem sum_wt (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (Y : Ω → ℕ) (E : Set Ω) [Fintype Ω] :
    (∫ ω, expWt a Y E ω ∂P) =
      ∑ i ∈ univ.image Y, a^(4*i) * P.real {ω | ω ∈ E ∧ Y ω = i} := by
  classical
  let f (i : ℕ) (ω : Ω) := a^(4*i) * ({w | w ∈ E ∧ Y w = i} : Set Ω).indicator 1 ω
  have he (ω : Ω) : expWt a Y E ω = ∑ i ∈ univ.image Y, f i ω := by
    rw [sum_eq_single_of_mem (Y ω) (mem_image_of_mem _ (mem_univ ω))]
    · by_cases h : ω ∈ E <;> simp [f,expWt,h]
    · intro j _ hj
      simp [f,Set.indicator,Ne.symm hj]
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro i _
  rw [show f i = fun ω => a^(4*i) * ({w | w ∈ E ∧ Y w = i} : Set Ω).indicator 1 ω from rfl,
    integral_const_mul,integral_indicator_one (Set.to_countable _).measurableSet]

namespace Walk

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem pos (h : Walk P X G N q a) : 0 < a := lt_of_lt_of_le (by norm_num) h.base

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem one (h : Walk P X G N q a) : 1 ≤ a := le_trans (by norm_num) h.base

private theorem bad_expectation (h : Walk P X G N q a) (ht : t < q) :
    a^8 * (∫ ω, expWt a (X t) (miss N X G t) ω ∂P) ≤ ∫ ω, expWt a (X t) (G t) ω ∂P := by
  letI := Fintype.ofFinite Ω
  rw [sum_wt,sum_wt,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.pos.le _)
  by_cases hi : N-t ≤ 4*i+4
  · have he : {ω | ω ∈ miss N X G t ∧ X t ω = i} =
        {ω | ω ∈ G (t+1) ∧ X t ω = i ∧ i-1 < X (t+1) ω} := by
      ext ω
      by_cases hv : X t ω = i <;> simp [miss,hv,show N ≤ 4*i+4+t by omega]
    rw [he]
    exact h.down t ht i hi
  · have he : {ω | ω ∈ miss N X G t ∧ X t ω = i} = ∅ := by
      ext ω
      by_cases hv : X t ω = i <;> simp [miss,hv,show ¬N ≤ 4*i+4+t by omega]
    rw [he,measureReal_empty,mul_zero]
    exact measureReal_nonneg

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
private theorem one_step (h : Walk P X G N q a) (ht : t < q) (ω : Ω) :
    a^4 * expWt a (X (t+1)) (G (t+1)) ω ≤
      a^4 * a^(N-(t+1)) + expWt a (X t) (G t) ω +
        a^8 * expWt a (X t) (miss N X G t) ω := by
  have ha := h.pos
  have hn := wt_nonneg ha.le (X t) (G t) ω
  have hm := wt_nonneg ha.le (X t) (miss N X G t) ω
  have hf : 0 ≤ a^4 * a^(N-(t+1)) := by positivity
  have hb : 0 ≤ a^8 * expWt a (X t) (miss N X G t) ω := by positivity
  by_cases hg : ω ∈ G (t+1)
  · have hs := h.step t ht ω hg
    have hk := h.keep t ht hg
    have hval : expWt a (X (t+1)) (G (t+1)) ω = a^(4*X (t+1) ω) :=
      Set.indicator_of_mem hg _
    rw [hval]
    by_cases hx : 4*X (t+1) ω ≤ N-(t+1)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one hx) (by positivity))
        ((le_add_of_nonneg_right hn).trans (le_add_of_nonneg_right hb))
    by_cases hmis : ω ∈ miss N X G t
    · have hv : expWt a (X t) (miss N X G t) ω = a^(4*X t ω) :=
        Set.indicator_of_mem hmis _
      apply le_trans _ (le_add_of_nonneg_left (add_nonneg hf hn))
      rw [hv,← pow_add,← pow_add]
      exact pow_le_pow_right₀ h.one (by omega)
    · have hj : X (t+1) ω ≤ X t ω - 1 := by
        by_contra! hbad
        exact hmis ⟨hg,by omega,hbad⟩
      apply le_trans _ (le_add_of_nonneg_right hb)
      apply le_trans _ (le_add_of_nonneg_left hf)
      have hv : expWt a (X t) (G t) ω = a^(4*X t ω) := Set.indicator_of_mem hk _
      rw [hv,← pow_add]
      exact pow_le_pow_right₀ h.one (by omega)
  · rw [expWt,Set.indicator_of_notMem hg,mul_zero]
    exact add_nonneg (add_nonneg hf hn) hb

private def expMean (P : Measure Ω) (a : ℝ) (X : ℕ → Ω → ℕ) (G : ℕ → Set Ω) (t : ℕ) :=
  ∫ ω, expWt a (X t) (G t) ω ∂P

private theorem estimate (h : Walk P X G N q a) (ht : t < q) :
    a^4 * expMean P a X G (t+1) ≤ a^4*a^(N-(t+1)) + 2 * expMean P a X G t := by
  have hi := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite (h.one_step ht)
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_const_mul] at hi
  exact hi.trans (by unfold expMean; linarith only [h.bad_expectation ht])

private theorem improve (h : Walk P X G N q a) (ht : t < q)
    (he : expMean P a X G t ≤ a^(N-t+1)) :
    expMean P a X G (t+1) ≤ 2 * a^(N-(t+1)) := by
  have hq := h.length
  have ha := h.base
  have h1 : 2 * a^2 ≤ a^4 := by
    nlinarith [show 2 ≤ a^2 by nlinarith, sq_nonneg (a^2-2)]
  have h2 : 2 * expMean P a X G t ≤ a^4 * a^(N-(t+1)) := by
    apply le_trans (mul_le_mul_of_nonneg_left he (by norm_num))
    rw [show N-t+1 = 2+(N-(t+1)) by omega,pow_add a 2,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg h.pos.le _)
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 4)
  linarith only [h.estimate ht,h2]

private theorem induction_bound (h : Walk P X G N q a) (ht : t ≤ q) :
    expMean P a X G t ≤ a^(N-t+1) := by
  induction t with
  | zero =>
    have hx (ω : Ω) : expWt a (X 0) (G 0) ω ≤ a^(N-0+1) := by
      by_cases hg : ω ∈ G 0
      · rw [expWt,Set.indicator_of_mem hg]
        exact pow_le_pow_right₀ h.one (h.start ω hg)
      · rw [expWt,Set.indicator_of_notMem hg]
        exact pow_nonneg h.pos.le _
    have hi := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hx
    simpa only [expMean,integral_const,probReal_univ,one_smul] using hi
  | succ t ih =>
    apply (h.improve ht (ih (Nat.le_of_succ_le ht))).trans
    rw [pow_succ, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h.base (pow_nonneg h.pos.le _)

private theorem markov (h : Walk P X G N q a) (t j : ℕ) :
    a^(4*j) * P.real {ω | ω ∈ G t ∧ j ≤ X t ω} ≤ expMean P a X G t := by
  let E := {ω | ω ∈ G t ∧ j ≤ X t ω}
  have hx (ω : Ω) : a^(4*j) * E.indicator 1 ω ≤ expWt a (X t) (G t) ω := by
    by_cases he : ω ∈ E
    · rw [Set.indicator_of_mem he,Pi.one_apply,mul_one,expWt,Set.indicator_of_mem he.1]
      exact pow_le_pow_right₀ h.one (Nat.mul_le_mul_left _ he.2)
    · rw [Set.indicator_of_notMem he,mul_zero]
      exact wt_nonneg h.pos.le _ _ _
  have hi := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hx
  rw [integral_const_mul,integral_indicator_one (Set.to_countable _).measurableSet] at hi
  exact hi

/-- Explicit terminal tail bound; p = 1/a⁸ gives 2 p^(j/2). -/
theorem terminal (h : Walk P X G N N a) (j : ℕ) :
    P.real {ω | ω ∈ G N ∧ j ≤ X N ω} ≤ 2 / a^(4*j) := by
  rw [le_div_iff₀ (pow_pos h.pos _),mul_comm]
  apply (h.markov N j).trans
  cases N with
  | succ N =>
    simpa using h.improve (t := N) (Nat.lt_succ_self N)
      (h.induction_bound (Nat.le_succ N))
  | zero =>
    have hx (ω : Ω) : expWt a (X 0) (G 0) ω ≤ 2 := by
      by_cases hg : ω ∈ G 0
      · have hv := h.start ω hg
        rw [expWt,Set.indicator_of_mem hg,show X 0 ω = 0 by omega,mul_zero,pow_zero]
        norm_num
      · rw [expWt,Set.indicator_of_notMem hg]
        norm_num
    have hi := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hx
    rw [integral_const,probReal_univ,one_smul] at hi
    exact hi

/-- An intermediate estimate allows the drift assumption to stop
L steps before the terminal time. -/
theorem cutoff {L : ℕ} (hL : L ≤ N) (h : Walk P X G N (N-L) a) :
    P.real {ω | ω ∈ G (N-L) ∧ L < X (N-L) ω} ≤ 1 / a^(3*L) := by
  have he := (h.markov (N-L) (L+1)).trans (h.induction_bound le_rfl)
  rw [show N-(N-L) = L by omega] at he
  rw [le_div_iff₀ (pow_pos h.pos _),mul_comm]
  apply le_of_mul_le_mul_left _ (pow_pos h.pos (L+1))
  rw [mul_one,← mul_assoc, ← pow_add]
  apply le_trans _ he
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by omega)) measureReal_nonneg

end Walk
end
end SpectralEdge.Bottom
