module

public import Bernoulli
public import BinomialBound
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The biased Littlewood–Offord inequality via antichains -/

@[expose] public section

namespace SpectralEdge.SmallBall
open MeasureTheory Finset Bernoulli
noncomputable section

variable {ι : Type} [Fintype ι] {p b : ℝ}

abbrev bits (ι : Type) [Fintype ι] (p : ℝ) := Measure.pi (fun _ : ι => bit p 1)

private def support (ω : ι → Bool) := univ.filter (fun i => ω i = true)

private theorem support_inj : Function.Injective (support (ι := ι)) := by
  intro a c h
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [support] using show i ∈ support a ↔ i ∈ support c by rw [h]

private theorem atom (hp : 0 < p) (hp' : p ≤ 1 / 2) (ω : ι → Bool) :
    (bits ι p).real {ω} = p ^ (support ω).card * (1 - p) ^ (Fintype.card ι - (support ω).card) := by
  have he : prob p 1 = p := by
    rw [prob_eq hp.le (by norm_num; linarith) (by decide)]
    simp
  have hi (x : Bool) : (bit p 1).real {x} = if x then p else 1 - p := by
    cases x
    · simp [Measure.real,bit_false,he,ENNReal.toReal_ofReal (show 0 ≤ 1-p by linarith)]
    · simp [Measure.real,bit_true,he,ENNReal.toReal_ofReal hp.le]
  have hc := Finset.card_filter_add_card_filter_not (s := univ) (fun i => ω i = true)
  rw [card_univ] at hc
  rw [Measure.real,bits, ← Set.univ_pi_singleton ω,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ i, (bit p 1).real {ω i}) = _
  simp_rw [hi]
  rw [prod_ite,prod_const,prod_const,support,← hc,Nat.add_sub_cancel_left]

theorem prob_eq_sum {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω → Prop) [DecidablePred E] :
    μ.real {ω | E ω} = ∑ ω ∈ univ.filter E, μ.real {ω} := by
  rw [← integral_indicator_one (Set.to_countable _).measurableSet,integral_fintype Integrable.of_finite,
    sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [Set.indicator,h]

variable [DecidableEq ι]

private theorem scalar_base (v : ι → ℝ) (z : ℝ)
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hn : 0 < Fintype.card ι) (hv : ∀ i, b/2 ≤ v i) :
    (bits ι p).real {ω | |z + ∑ i, if ω i then v i else 0| ≤ b/8} ≤
      10 / Real.sqrt (Fintype.card ι * p) := by
  let A := univ.filter (fun ω : ι → Bool => |z + ∑ i, if ω i then v i else 0| ≤ b/8)
  have hs {s : Finset ι} (h : s ∈ A.image support) : |z + ∑ i ∈ s, v i| ≤ b/8 := by
    obtain ⟨ω,hω,rfl⟩ := mem_image.mp h
    rw [support,sum_filter]
    exact (mem_filter.mp hω).2
  have ha : IsAntichain (· ⊆ ·) (A.image support : Set (Finset ι)) := by
    intro s hs' t ht' hne hst
    have ht : ¬t ⊆ s := fun h => hne (Subset.antisymm hst h)
    obtain ⟨i,hi,hi'⟩ := not_subset.mp ht
    have hsum := sum_le_sum_of_subset_of_nonneg (f := v) (insert_subset hi hst)
      (fun j _ _ => by linarith [hv j])
    rw [sum_insert hi'] at hsum
    linarith [(abs_le.mp (hs hs')).1,(abs_le.mp (hs ht')).2,hv i]
  have hlym := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) ha
  rw [sum_image (g := support) (fun _ _ _ _ h => support_inj h)] at hlym
  rw [prob_eq_sum]
  apply le_trans _ (show 10 / Real.sqrt (Fintype.card ι * p) *
      (∑ ω ∈ A, ((Fintype.card ι).choose (support ω).card : ℝ)⁻¹) ≤ _ by
    exact mul_le_of_le_one_right (by positivity) hlym)
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have hc : 0 < ((Fintype.card ι).choose (support ω).card : ℝ) := by
    exact_mod_cast Nat.choose_pos (card_le_univ _)
  rw [atom hp hp',← div_eq_mul_inv,le_div_iff₀ hc]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using
    binomial _ (support ω).card hp hp' hn


private theorem scalar_sub (v : ι → ℝ) (z : ℝ) (Q : ι → Prop) [DecidablePred Q]
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hn : 0 < Fintype.card {i // Q i}) (hv : ∀ i, Q i → b/2 ≤ v i) :
    (bits ι p).real {ω | |z + ∑ i, if ω i then v i else 0| ≤ b/8} ≤
      10 / Real.sqrt (Fintype.card {i // Q i} * p) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Bool) (fun i => Q i)
  have he : MeasurePreserving e (bits ι p)
      ((bits ({i // Q i}) p).prod (bits {i // ¬ Q i} p)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => bit p 1) (fun i => Q i)
  let offset (y : {i // ¬ Q i} → Bool) := z + ∑ i, if y i then v i else 0
  let S : Set (({i // Q i} → Bool) × ({i // ¬ Q i} → Bool)) :=
    {w | |offset w.2 + ∑ i, if w.1 i then v i else 0| ≤ b/8}
  have hs : {ω : ι → Bool | |z + ∑ i, if ω i then v i else 0| ≤ b/8} = e ⁻¹' S := by
    ext ω
    change |z + ∑ i, if ω i then v i else 0| ≤ b/8 ↔
      |(z + ∑ i : {i // ¬ Q i}, if ω i then v i else 0) +
        ∑ i : {i // Q i}, if ω i then v i else 0| ≤ b/8
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => Q i), add_assoc]
    rw [add_comm (∑ _ : {i // Q i},_)]
  rw [hs,Measure.real,← Measure.map_apply he.measurable (Set.to_countable S).measurableSet,
    he.map_eq,← measureReal_def,← integral_indicator_one (Set.to_countable _).measurableSet,
    integral_prod_symm _ Integrable.of_finite]
  apply le_trans _ (show (∫ _ : {i // ¬ Q i} → Bool, 10 / Real.sqrt (Fintype.card {i // Q i} * p)
    ∂bits _ p) ≤ _ by simp)
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro y
  let T : Set ({i // Q i} → Bool) := {w | |offset y + ∑ i, if w i then v i else 0| ≤ b/8}
  change (∫ x, T.indicator 1 x ∂bits ({i // Q i}) p) ≤ _
  rw [integral_indicator_one (Set.to_countable _).measurableSet]
  exact scalar_base (fun i : {i // Q i} => v i) (offset y) hb hp hp' hn (fun i => hv _ i.prop)


theorem scalar (v : ι → ℝ) (z : ℝ) (J : Finset ι)
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hn : J.Nonempty) (hv : ∀ i ∈ J, b/2 ≤ v i) :
    (bits ι p).real {ω | |z + ∑ i, if ω i then v i else 0| ≤ b/8} ≤
      10 / Real.sqrt (J.card * p) := by
  simpa using scalar_sub v z (fun i => i ∈ J) hb hp hp' (by simpa using card_pos.mpr hn) hv

end
end SpectralEdge.SmallBall
