module

public import Campbell

/-!
## The two-radius marked Poisson identity

The two coordinates of each mark may be dependent. We assume independence
across marks, independence from the count, and independence of the auxiliary
vector V from the entire marked process. No assumption on the law of V is
needed in this identity.
-/

@[expose] public section

namespace SpectralEdge.JointCampbell
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

abbrev Vec := ℝ × ℝ

variable {Ω : Type} [MeasurableSpace Ω]

/-- The sample includes all unused marks, indexed from zero. -/
structure Marked (P : Measure Ω) (d : ℝ) (N : Ω → ℕ) (Y : ℕ → Ω → Vec)
    (V : Ω → Vec) : Prop where
  hd : 0 ≤ d
  count : ∀ n : ℕ, P.real {ω | N ω = n} = Real.exp (-d) * d^n / (n.factorial : ℝ)
  measN : Measurable N
  measY : ∀ i, Measurable (Y i)
  measV : Measurable V
  iid : iIndepFun Y P
  same : ∀ i, IdentDistrib (Y i) (Y 0) P P
  independent : IndepFun N (fun ω i => Y i ω) P
  independentV : IndepFun (fun ω => (N ω, fun i => Y i ω)) V P

/-- Add the marks at both radii, with the same realization of the count. -/
def total (η : Vec) (N : Ω → ℕ) (Y : ℕ → Ω → Vec) (ω : Ω) : Vec :=
  η + ∑ i ∈ Finset.range (N ω), Y i ω

variable {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ}
    {N : Ω → ℕ} {Y : ℕ → Ω → Vec} {V : Ω → Vec}

private theorem decouple {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {A : Ω → α} {B : Ω → β} (hA : Measurable A) (hB : Measurable B)
    (hi : IndepFun A B P) (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (A ω, B ω) ∂P) = ∫⁻ ω, ∫⁻ ω', f (A ω, B ω') ∂P ∂P := by
  have he : IdentDistrib (fun ω => (A ω, B ω)) (Prod.map A B) P (P.prod P) := by
    refine ⟨(hA.prodMk hB).aemeasurable, (hA.prodMap hB).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hi,
      Measure.map_prod_map P P hA hB]
  exact (he.comp hf).lintegral_eq.trans
    (lintegral_prod _ (hf.comp (hA.prodMap hB)).aemeasurable)

private theorem varying {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (n : α → ℕ) (hn : Measurable n) (g : ℕ → α → β)
    (hg : ∀ k, Measurable (g k)) : Measurable (fun z => g (n z) z) := by
  have hm : Measurable (fun p : α × ℕ => g p.2 p.1) := measurable_from_prod_countable_left hg
  exact hm.comp (measurable_id.prodMk hn)

theorem total_measurable (η : Vec) (hn : Measurable N) (hy : ∀ i, Measurable (Y i)) :
    Measurable (total η N Y) :=
  varying N hn (fun n ω => η + ∑ i ∈ Finset.range n, Y i ω)
    (fun n => measurable_const.add ((Finset.range n).measurable_sum
      (f := Y) (fun i _ => hy i)))

/-- Conditioning on the count only changes the number of marks used. -/
private theorem mixture (h : Marked P d N Y V) (g : ℕ → (ℕ → Vec) → ℝ≥0∞)
    (hg : ∀ n, Measurable (g n)) :
    (∫⁻ ω, g (N ω) (fun i => Y i ω) ∂P) =
      ∑' n : ℕ, P {ω | N ω = n} * ∫⁻ ω, g n (fun i => Y i ω) ∂P := by
  have hm : Measurable (fun p : ℕ × (ℕ → Vec) => g p.1 p.2) :=
    varying Prod.fst measurable_fst (fun n p => g n p.2)
      (fun n => (hg n).comp measurable_snd)
  have he := decouple h.measN (measurable_pi_iff.mpr h.measY) h.independent _ hm
  let k (n : ℕ) := ∫⁻ ω, g n (fun i => Y i ω) ∂P
  refine he.trans ?_
  change (∫⁻ ω, k (N ω) ∂P) = _
  rw [← lintegral_map (show Measurable k from .of_discrete) h.measN, lintegral_countable']
  apply tsum_congr
  intro n
  rw [Measure.map_apply h.measN (measurableSet_singleton n), mul_comm]
  rfl

private theorem count_recursion (h : Marked P d N Y V) (n : ℕ) :
    P {ω | N ω = n+1} * ((n+1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal d * P {ω | N ω = n} := by
  have hr : P.real {ω | N ω = n+1} * ((n+1 : ℕ) : ℝ) =
      d * P.real {ω | N ω = n} := by
    rw [h.count, h.count, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hc : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hp := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul h.hd,
    ofReal_measureReal, ofReal_measureReal, ENNReal.ofReal_natCast] at hp
  exact hp

/-- Any permutation of a finite block of marks preserves its joint law. -/
private theorem exchange (h : Marked P d N Y V) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    IdentDistrib (fun ω (i : Fin k) => Y i.val ω)
      (fun ω (i : Fin k) => Y (σ i).val ω) P P := by
  have hm (i : Fin k) := (h.measY i.val).aemeasurable (μ := P)
  refine ⟨(measurable_pi_iff.mpr (fun i : Fin k => h.measY i.val)).aemeasurable,
    (measurable_pi_iff.mpr (fun i => h.measY (σ i).val)).aemeasurable, ?_⟩
  have hi := h.iid.precomp (Fin.val_injective (n := k))
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hi,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => hm (σ i))).mp (hi.precomp σ.injective)]
  congr 1
  funext i
  exact ((h.same i.val).trans (h.same (σ i).val).symm).map_eq

private def partialSum (η : Vec) (n : ℕ) (m : ℕ → Vec) :=
  η + ∑ i ∈ Finset.range n, m i

private theorem partial_meas (η : Vec) (n : ℕ) : Measurable (partialSum η n) :=
  measurable_const.add ((Finset.range n).measurable_sum
    (f := fun i (m : ℕ → Vec) => m i) (fun i _ => measurable_pi_apply i))

/-- Move a distinguished mark to the last position. Deleting it leaves
precisely the sum of the preceding n marks. -/
private theorem swap_last (h : Marked P d N Y V) (η : Vec)
    (f : Vec × Vec → ℝ≥0∞) (hf : Measurable f)
    (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    (∫⁻ ω, f (partialSum η (n+1) (fun j => Y j ω) - Y i ω, Y i ω) ∂P) =
      ∫⁻ ω, f (partialSum η n (fun j => Y j ω), Y n ω) ∂P := by
  let a : Fin (n+1) := ⟨i, Finset.mem_range.mp hi⟩
  let σ := Equiv.swap a (Fin.last n)
  let g := fun z : Fin (n+1) → Vec => f ((η + ∑ j, z j) - z a, z a)
  have hs : Measurable (fun z : Fin (n+1) → Vec => η + ∑ j, z j) :=
    measurable_const.add (Finset.univ.measurable_sum
      (f := fun j (z : Fin (n+1) → Vec) => z j) (fun j _ => measurable_pi_apply j))
  have hg : Measurable g := hf.comp
    ((hs.sub (measurable_pi_apply a)).prodMk (measurable_pi_apply a))
  have e := ((exchange h σ).comp hg).lintegral_eq
  have he (ω : Ω) :
      (∑ j, Y (σ j).val ω) = ∑ j, Y (j : Fin (n+1)).val ω :=
    Equiv.sum_comp σ (fun j => Y j.val ω)
  have hr (ω : Ω) :
      (∑ j, Y (j : Fin (n+1)).val ω) = ∑ j ∈ Finset.range (n+1), Y j ω :=
    Fin.sum_univ_eq_sum_range (fun j => Y j ω) _
  have ha : σ a = Fin.last n := Equiv.swap_apply_left _ _
  have hc (ω : Ω) :
      (η + ∑ j ∈ Finset.range (n+1), Y j ω) - Y n ω = partialSum η n (fun j => Y j ω) := by
    rw [Finset.sum_range_succ, ← add_assoc, add_sub_cancel_right]
    rfl
  simp only [Function.comp_apply, g, he, hr, ha, Fin.val_last, hc] at e
  exact e

/-- The last mark is independent of the preceding sum and has the
same law as the zeroth mark on a fresh sample. -/
private theorem fresh (h : Marked P d N Y V) (η : Vec)
    (f : Vec × Vec → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    (∫⁻ ω, f (partialSum η n (fun j => Y j ω), Y n ω) ∂P) =
      ∫⁻ ω, ∫⁻ ω', f (partialSum η n (fun j => Y j ω), Y 0 ω') ∂P ∂P := by
  let A := fun ω => partialSum η n (fun j => Y j ω)
  have hA : Measurable A := (partial_meas η n).comp (measurable_pi_iff.mpr h.measY)
  have hi : IndepFun A (Y n) P := by
    have hi' := h.iid.indepFun_finsetSum_of_notMem h.measY
      (show n ∉ Finset.range n by simp)
    have he : A = (fun x : Vec => η + x) ∘ (∑ i ∈ Finset.range n, Y i) := by
      funext ω
      simp only [A, partialSum, Function.comp_apply, Finset.sum_apply]
    rw [he]
    exact hi'.comp (measurable_const.add measurable_id) measurable_id
  refine (decouple hA (h.measY n) hi f hf).trans ?_
  apply lintegral_congr
  intro ω
  exact ((h.same n).comp (hf.comp (measurable_const.prodMk measurable_id))).lintegral_eq

private def removed (η : Vec) (f : Vec × Vec → ℝ≥0∞) (n : ℕ) (m : ℕ → Vec) :=
  ∑ i ∈ Finset.range n, f (partialSum η n m - m i, m i)

private theorem removed_meas (η : Vec) (f : Vec × Vec → ℝ≥0∞) (hf : Measurable f)
    (n : ℕ) : Measurable (removed η f n) :=
  (Finset.range n).measurable_sum
    (f := fun i m => f (partialSum η n m - m i, m i))
    (fun i _ => hf.comp (((partial_meas η n).sub (measurable_pi_apply i)).prodMk
      (measurable_pi_apply i)))

private theorem fixed (h : Marked P d N Y V) (η : Vec)
    (f : Vec × Vec → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    (∫⁻ ω, removed η f (n+1) (fun j => Y j ω) ∂P) =
      ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, ∫⁻ ω',
        f (partialSum η n (fun j => Y j ω), Y 0 ω') ∂P ∂P := by
  let a (i : ℕ) (ω : Ω) := f (partialSum η (n+1) (fun j => Y j ω) - Y i ω, Y i ω)
  have hm := (partial_meas η (n+1)).comp (measurable_pi_iff.mpr h.measY)
  have ha (i : ℕ) : Measurable (a i) := hf.comp ((hm.sub (h.measY i)).prodMk (h.measY i))
  unfold removed
  rw [lintegral_finsetSum _ (f := a) (fun i _ => ha i), ← fresh h η f hf n]
  have he := Finset.sum_congr (rfl : Finset.range (n+1) = Finset.range (n+1))
    (fun i hi => swap_last h η f hf n i hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
  exact he

/-- Shift the count after distinguishing one mark; the factor n+1
cancels against the Poisson probabilities. -/
private theorem scalar (h : Marked P d N Y V) (η : Vec)
    (f : Vec × Vec → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, removed η f (N ω) (fun j => Y j ω) ∂P) =
      ENNReal.ofReal d * ∫⁻ ω, ∫⁻ ω', f (total η N Y ω, Y 0 ω') ∂P ∂P := by
  let k (n : ℕ) (m : ℕ → Vec) := ∫⁻ ω', f (partialSum η n m, Y 0 ω') ∂P
  have hk (n : ℕ) : Measurable (k n) := by
    have hm : Measurable (fun z : (ℕ → Vec) × Ω => f (partialSum η n z.1, Y 0 z.2)) :=
      hf.comp (((partial_meas η n).comp measurable_fst).prodMk ((h.measY 0).comp measurable_snd))
    exact hm.lintegral_prod_right'
  change _ = ENNReal.ofReal d * ∫⁻ ω, k (N ω) (fun i => Y i ω) ∂P
  rw [mixture h (removed η f) (removed_meas η f hf), mixture h k hk,
    tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  have hz : (∫⁻ ω, removed η f 0 (fun j => Y j ω) ∂P) = 0 := by simp [removed]
  rw [hz, mul_zero, zero_add]
  apply tsum_congr
  intro n
  rw [fixed h η f hf n, ← mul_assoc, count_recursion h n, mul_assoc]

/-- Integrate over the independent auxiliary variable without requiring
a conditional probability kernel. -/
private theorem auxiliary (h : Marked P d N Y V)
    (g : ℕ → ((ℕ → Vec) × Vec) → ℝ≥0∞) (hg : ∀ n, Measurable (g n)) :
    (∫⁻ ω, g (N ω) ((fun i => Y i ω), V ω) ∂P) =
      ∫⁻ ω', ∫⁻ ω, g (N ω) ((fun i => Y i ω), V ω') ∂P ∂P := by
  let k (z : Vec × ℕ × (ℕ → Vec)) := g z.2.1 (z.2.2, z.1)
  have hk : Measurable k :=
    varying (fun z : Vec × ℕ × (ℕ → Vec) => z.2.1) measurable_snd.fst (fun n z => g n (z.2.2, z.1))
      (fun n => (hg n).comp (measurable_snd.snd.prodMk measurable_fst))
  exact decouple h.measV (h.measN.prodMk (measurable_pi_iff.mpr h.measY))
    h.independentV.symm k hk

/-- Marked Poisson deletion formula for nonnegative functions,
including those with infinite integral. In each summand the same mark
is removed in both coordinates. -/
theorem lintegral (h : Marked P d N Y V) (η : Vec) (φ : Vec → Vec → Vec → ℝ≥0∞)
    (hm : Measurable (fun z : Vec × Vec × Vec => φ z.1 z.2.1 z.2.2)) :
    (∫⁻ ω, ∑ i ∈ Finset.range (N ω),
      φ (total η N Y ω - Y i ω) (V ω) (Y i ω) ∂P) =
      ENNReal.ofReal d * ∫⁻ p, φ (total η N Y p.1) (V p.1) (Y 0 p.2) ∂P.prod P := by
  let g (n : ℕ) (z : (ℕ → Vec) × Vec) := ∑ i ∈ Finset.range n,
    φ (partialSum η n z.1 - z.1 i) z.2 (z.1 i)
  have hg (n : ℕ) : Measurable (g n) := by
    apply Finset.measurable_sum
    intro i _
    have hi : Measurable (fun p : (ℕ → Vec) × Vec => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact hm.comp ((((partial_meas η n).comp measurable_fst).sub hi).prodMk
      (measurable_snd.prodMk hi))
  let k (n : ℕ) (z : (ℕ → Vec) × Vec) := ∫⁻ ω',
    φ (partialSum η n z.1) z.2 (Y 0 ω') ∂P
  have hk (n : ℕ) : Measurable (k n) := by
    have he : Measurable (fun p : ((ℕ → Vec) × Vec) × Ω =>
        φ (partialSum η n p.1.1) p.1.2 (Y 0 p.2)) :=
      hm.comp (((partial_meas η n).comp measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk ((h.measY 0).comp measurable_snd)))
    exact he.lintegral_prod_right'
  have hp : Measurable (fun p : Ω × Ω => φ (total η N Y p.1) (V p.1) (Y 0 p.2)) :=
    hm.comp (((total_measurable η h.measN h.measY).comp measurable_fst).prodMk
      ((h.measV.comp measurable_fst).prodMk ((h.measY 0).comp measurable_snd)))
  rw [lintegral_prod _ hp.aemeasurable]
  change (∫⁻ ω, g (N ω) ((fun i => Y i ω), V ω) ∂P) =
    ENNReal.ofReal d * ∫⁻ ω, k (N ω) ((fun i => Y i ω), V ω) ∂P
  rw [auxiliary h g hg, auxiliary h k hk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω'
  exact scalar h η (fun z => φ z.1 (V ω') z.2)
    (hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

private def terms (η : Vec) (N : Ω → ℕ) (Y : ℕ → Ω → Vec) (V : Ω → Vec)
    (φ : Vec → Vec → Vec → ℝ) (ω : Ω) :=
  ∑ i ∈ Finset.range (N ω), φ (total η N Y ω - Y i ω) (V ω) (Y i ω)

private def freshTest (η : Vec) (N : Ω → ℕ) (Y : ℕ → Ω → Vec) (V : Ω → Vec)
    (φ : Vec → Vec → Vec → ℝ) (p : Ω × Ω) :=
  φ (total η N Y p.1) (V p.1) (Y 0 p.2)

/-- For a nonnegative real test, the Poisson formula simultaneously
gives finiteness of the integral of the random sum and its exact value. -/
private theorem positive (h : Marked P d N Y V) (η : Vec) (φ : Vec → Vec → Vec → ℝ)
    (hm : Measurable (fun z : Vec × Vec × Vec => φ z.1 z.2.1 z.2.2))
    (hn : ∀ a b c, 0 ≤ φ a b c) (hi : Integrable (freshTest η N Y V φ) (P.prod P)) :
    Integrable (terms η N Y V φ) P ∧
      (∫ ω, terms η N Y V φ ω ∂P) = d * ∫ p, freshTest η N Y V φ p ∂P.prod P := by
  have hs : Measurable (terms η N Y V φ) := by
    let k (i : ℕ) (ω : Ω) := φ (total η N Y ω - Y i ω) (V ω) (Y i ω)
    have hk (i : ℕ) : Measurable (k i) :=
      hm.comp (((total_measurable η h.measN h.measY).sub (h.measY i)).prodMk
        (h.measV.prodMk (h.measY i)))
    exact varying N h.measN (fun n ω => ∑ i ∈ Finset.range n, k i ω)
      (fun n => (Finset.range n).measurable_sum (f := k) (fun i _ => hk i))
  have hsp : 0 ≤ᶠ[ae P] terms η N Y V φ :=
    Eventually.of_forall fun _ => Finset.sum_nonneg (fun _ _ => hn _ _ _)
  have hfp : 0 ≤ᶠ[ae (P.prod P)] freshTest η N Y V φ :=
    Eventually.of_forall fun _ => hn _ _ _
  have he : (∫⁻ ω, ENNReal.ofReal (terms η N Y V φ ω) ∂P) =
      ENNReal.ofReal d * ∫⁻ p, ENNReal.ofReal (freshTest η N Y V φ p) ∂P.prod P := by
    refine Eq.trans ?_ (lintegral h η (fun a b c => ENNReal.ofReal (φ a b c))
      hm.ennreal_ofReal)
    apply lintegral_congr
    intro ω
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => hn _ _ _)
  constructor
  · refine ⟨hs.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hsp).mpr ?_⟩
    rw [he]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.lintegral_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hsp hs.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hfp hi.aestronglyMeasurable,
      he, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.hd]

/-- A product-space integrability hypothesis controls even the sum of
the absolute values of the individual terms before cancellation. -/
theorem integrable_sum_abs (h : Marked P d N Y V) (η : Vec) (φ : Vec → Vec → Vec → ℝ)
    (hm : Measurable (fun z : Vec × Vec × Vec => φ z.1 z.2.1 z.2.2))
    (hi : Integrable (fun p : Ω × Ω => φ (total η N Y p.1) (V p.1) (Y 0 p.2)) (P.prod P)) :
    Integrable (fun ω => ∑ i ∈ Finset.range (N ω),
      |φ (total η N Y ω - Y i ω) (V ω) (Y i ω)|) P :=
  (positive h η (fun a b c => |φ a b c|) hm.norm (fun _ _ _ => abs_nonneg _) hi.abs).1

/-- The signed Poisson formula. Decompose φ as (φ + |φ|) − |φ|,
so both nonnegative identities have finite right-hand sides. -/
theorem integral (h : Marked P d N Y V) (η : Vec) (φ : Vec → Vec → Vec → ℝ)
    (hm : Measurable (fun z : Vec × Vec × Vec => φ z.1 z.2.1 z.2.2))
    (hi : Integrable (fun p : Ω × Ω => φ (total η N Y p.1) (V p.1) (Y 0 p.2)) (P.prod P)) :
    Integrable (fun ω => ∑ i ∈ Finset.range (N ω),
      φ (total η N Y ω - Y i ω) (V ω) (Y i ω)) P ∧
    (∫ ω, ∑ i ∈ Finset.range (N ω),
      φ (total η N Y ω - Y i ω) (V ω) (Y i ω) ∂P) =
      d * ∫ p, φ (total η N Y p.1) (V p.1) (Y 0 p.2) ∂P.prod P := by
  let a (x v y : Vec) := |φ x v y|
  let b (x v y : Vec) := φ x v y + a x v y
  have ha : Integrable (freshTest η N Y V a) (P.prod P) := hi.abs
  have hb : Integrable (freshTest η N Y V b) (P.prod P) := hi.add hi.abs
  obtain ⟨iat, ea⟩ := positive h η a hm.norm (fun _ _ _ => abs_nonneg _) ha
  have hn (x v y : Vec) : 0 ≤ b x v y := by
    unfold b a
    linarith only [neg_le_abs (φ x v y)]
  obtain ⟨ibt, eb⟩ := positive h η b (hm.add hm.norm) hn hb
  have et : terms η N Y V φ = terms η N Y V b - terms η N Y V a := by
    funext ω
    simp only [terms, b, Pi.sub_apply, Finset.sum_add_distrib, add_sub_cancel_right]
  have ef : freshTest η N Y V φ = freshTest η N Y V b - freshTest η N Y V a := by
    funext p
    simp only [freshTest, b, Pi.sub_apply, add_sub_cancel_right]
  change Integrable (terms η N Y V φ) P ∧
    (∫ ω, terms η N Y V φ ω ∂P) = d * ∫ p, freshTest η N Y V φ p ∂P.prod P
  rw [et, ef, integral_sub' ibt iat, integral_sub' hb ha, eb, ea, mul_sub]
  exact ⟨ibt.sub iat, rfl⟩

end
end SpectralEdge.JointCampbell
