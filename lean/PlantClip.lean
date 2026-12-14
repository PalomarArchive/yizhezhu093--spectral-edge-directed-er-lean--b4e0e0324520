module

public import PlantDefs
public import UniqueRows

/-!
# Selection by a clipped change of measure

For the ordinary row distribution P and the denser one Q we bound
the mean under Q of dQ/dP by exp(D²). Clipping dQ/dP at twice that
bound retains at least half the mass. Thus a fixed fraction of P can
be represented by a probability measure dominated by twice Q.
-/

@[expose] public section

namespace SpectralEdge.Plant
open Bernoulli MeasureTheory Real Finset Heavy Unique
noncomputable section

variable {d D : ℝ} {n : ℕ}

def chance (D : ℝ) := 1/(4*exp (D^2))

theorem chance_pos (D : ℝ) : 0 < chance D := by unfold chance; positivity

theorem chance_lt (D : ℝ) : chance D < 1 := by
  rw [chance,div_lt_one (by positivity)]
  linarith only [one_le_exp_iff.mpr (sq_nonneg D)]

def coin (D : ℝ) := bit (chance D) 1

instance (D : ℝ) : IsProbabilityMeasure (coin D) := by unfold coin; infer_instance

theorem coin_true (D : ℝ) : (coin D).real {true} = chance D := by
  change atom _ 1 true = _
  rw [atom_true,prob_eq (chance_pos D).le (by simpa using (chance_lt D).le) zero_lt_one,
      Nat.cast_one,div_one]

theorem coin_false (D : ℝ) : (coin D).real {false} = 1 - chance D := by
  change atom _ 1 false = _
  rw [atom_false,prob_eq (chance_pos D).le (by simpa using (chance_lt D).le) zero_lt_one,
      Nat.cast_one,div_one]

structure Split (d D : ℝ) (n : ℕ) where
  part : Bool → Measure (Row n)
  prob : ∀ b, IsProbabilityMeasure (part b)
  marginal : ∀ σ, (∑ b, (coin D).real {b} * (part b).real {σ}) = (baseline d n).real {σ}
  dom : ∀ E, (part true).real E ≤ 2 * (baseline D n).real E

attribute [instance] Split.prob

theorem baseline_atom (d : ℝ) (σ : Row n) :
    (baseline d n).real {σ} = mass (fun _ => d) σ := by
  rw [Measure.real,baseline,← Set.univ_pi_singleton σ,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem finite_event {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsFiniteMeasure P] (E : Set X) :
    P.real E = ∑ x, P.real {x} * E.indicator (fun _ => (1:ℝ)) x := by
  rw [← integral_indicator_one (Set.Finite.measurableSet (Set.toFinite E)),
    integral_fintype Integrable.of_finite]
  rfl

private theorem build_measure (p : Row n → ℝ) (hp : ∀ x, 0 ≤ p x) (h : ∑ x, p x = 1) :
    ∃ P : Measure (Row n), IsProbabilityMeasure P ∧ ∀ x, P.real {x} = p x := by
  let P := ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
  refine ⟨P,⟨?_⟩,?_⟩
  · simp only [P,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),h,ENNReal.ofReal_one]
  intro x
  simp [P,Measure.real,Measure.finsetSum_apply,Set.indicator,ENNReal.toReal_ofReal (hp x)]

private theorem clipped (h : Params d D n) :
    ∃ W : Row n → ℝ, 1/2 ≤ (∑ σ, W σ) ∧ ∀ σ, 0 ≤ W σ ∧ W σ ≤ mass (fun _ => D) σ ∧
      W σ ≤ 2*exp (D^2) * mass (fun _ => d) σ := by
  let P := mass (n := n) (fun _ => d)
  let Q := mass (n := n) (fun _ => D)
  let L (σ : Row n) := ∏ j, atom D n (σ j) / atom d n (σ j)
  let M := 2*exp (D^2)
  have hm : 0 < M := by unfold M; positivity
  have hp (σ : Row n) : 0 < P σ := prod_pos fun _ _ => h.pos _
  have hl (σ : Row n) : 0 ≤ L σ := prod_nonneg fun _ _ =>
    div_nonneg measureReal_nonneg (h.pos _).le
  have he (σ : Row n) : P σ * L σ = Q σ := by
    dsimp only [P,Q,L,mass]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => mul_div_cancel₀ _ (h.pos (σ j)).ne'
  have h₁ : atom D n true / atom d n true ≤ D := by
    rw [atom_true,atom_true,h.large,h.small,div_div_div_cancel_right₀ h.n_pos.ne']
    exact div_le_self h.q_pos.le h.hd.le
  have h₀ : atom D n false / atom d n false ≤ 1 := by
    rw [div_le_one (h.pos _),atom_false,atom_false,h.large,h.small]
    exact sub_le_sub_left (div_le_div_of_nonneg_right h.hq h.n_pos.le) _
  have hb : (∑ b, atom D n b * (atom D n b / atom d n b)) ≤ exp (D/n*D) := by
    rw [Fintype.sum_bool]
    refine le_trans ?_ (add_one_le_exp _)
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ atom D n true from measureReal_nonneg)).trans_eq
        (by rw [atom_true,h.large])
    · refine (mul_le_of_le_one_right (show 0 ≤ atom D n false from measureReal_nonneg) h₀).trans ?_
      rw [atom_false]
      exact sub_le_self _ (prob_nonneg _ _)
  have hb' : (∑ σ, Q σ * L σ) ≤ exp (D^2) := by
    rw [show (∑ σ, Q σ * L σ) = _ from avg_product (fun _ : Fin n => D)
      (fun _ b => atom D n b / atom d n b)]
    refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun b _ => mul_nonneg measureReal_nonneg
      (div_nonneg measureReal_nonneg (h.pos b).le)) (fun _ _ => hb)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
    congr 1
    have hn := h.n_pos.ne'
    field_simp
  let W := fun σ => min (Q σ) (M * P σ)
  refine ⟨W,?_,fun σ => ⟨le_min (mass_nonneg _ _) (mul_nonneg hm.le (hp σ).le),
    min_le_left _ _,min_le_right _ _⟩⟩
  have hc (σ : Row n) : M*(Q σ - W σ) ≤ Q σ * L σ := by
    by_cases hh : Q σ ≤ M * P σ
    · rw [show W σ = Q σ from min_eq_left hh,sub_self,mul_zero]
      exact mul_nonneg (mass_nonneg _ _) (hl _)
    rw [show W σ = M * P σ from min_eq_right (le_of_not_ge hh)]
    have hml : M ≤ L σ := le_of_mul_le_mul_left (by rw [he,mul_comm]; exact le_of_not_ge hh)
      (hp σ)
    calc
      _ ≤ M * Q σ := mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg hm.le (hp σ).le)) hm.le
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hml (mass_nonneg _ _)
  have ha := (sum_le_sum (s := univ) (fun σ _ => hc σ)).trans hb'
  rw [← mul_sum,sum_sub_distrib,show ∑ σ, Q σ = 1 from avg_const _] at ha
  apply le_of_mul_le_mul_left _ hm
  dsimp only [M] at ha ⊢
  linarith only [ha]

theorem split_exists (h : Params d D n) : Nonempty (Split d D n) := by
  obtain ⟨W,hZ,hW⟩ := clipped h
  let Z := ∑ σ, W σ
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  let A := fun σ => W σ / Z
  have ha (σ) : 0 ≤ A σ := div_nonneg (hW σ).1 hz.le
  have ha' : ∑ σ, A σ = 1 := by unfold A; rw [← sum_div,div_self hz.ne']
  have hb (σ) : A σ ≤ 2 * W σ := by
    apply (div_le_iff₀ hz).mpr
    dsimp only [Z]
    linarith only [mul_le_mul_of_nonneg_left hZ (hW σ).1]
  have he (σ) : chance D * A σ ≤ mass (fun _ => d) σ := by
    refine (mul_le_mul_of_nonneg_left (hb σ) (chance_pos D).le).trans ?_
    rw [chance,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [(hW σ).2.2]
  let B := fun σ => (mass (fun _ => d) σ - chance D * A σ)/(1-chance D)
  have hp : 0 < 1-chance D := sub_pos.mpr (chance_lt D)
  have hn (σ) : 0 ≤ B σ := div_nonneg (sub_nonneg.mpr (he σ)) hp.le
  have hm : ∑ σ, B σ = 1 := by
    unfold B
    rw [← sum_div,sum_sub_distrib,avg_const,← mul_sum,ha',mul_one,div_self hp.ne']
  obtain ⟨P,hP,hP'⟩ := build_measure A ha ha'
  obtain ⟨Q,hQ,hQ'⟩ := build_measure B hn hm
  refine ⟨⟨fun b => if b then P else Q,?_,?_,?_⟩⟩
  · intro b
    cases b
    · exact hQ
    · exact hP
  · intro σ
    simp only [Fintype.sum_bool,coin_true,coin_false,Bool.false_eq_true,if_false,if_true,
      hP',hQ',B,mul_div_cancel₀ _ hp.ne',add_sub_cancel,baseline_atom]
  intro E
  change P.real E ≤ _
  rw [finite_event,finite_event (baseline D n),mul_sum]
  apply sum_le_sum
  intro σ _
  rw [hP',baseline_atom,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hb σ).trans (by gcongr; exact (hW σ).2.1)) ?_
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _


end
end SpectralEdge.Plant
