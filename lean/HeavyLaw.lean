module

public import Bernoulli

/-!
# Planting heavy rows and columns

The set T specifies the already planted vertices. An edge incident to T
has parameter q/n, and all other entries have parameter d/n. For new
vertex i only edges avoiding T and incident to i are refreshed.
-/

@[expose] public section

namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset
open scoped Classical
noncomputable section

abbrev Index (n : ℕ) := Fin n × Fin n
variable {n : ℕ} {d q : ℝ}

def rate (d q : ℝ) (T : Finset (Fin n)) (e : Index n) :=
  if e.1 ∈ T ∨ e.2 ∈ T then q else d

def fixed (d q : ℝ) (T : Finset (Fin n)) : Measure (Ω n) :=
  Measure.pi (fun e => bit (rate d q T e) n)

instance (d q : ℝ) (T : Finset (Fin n)) : IsProbabilityMeasure (fixed d q T) := by
  unfold fixed
  infer_instance

theorem fixed_empty (d q : ℝ) (n : ℕ) :
    fixed d q (∅ : Finset (Fin n)) = law d n := by simp [fixed,rate,law]

def atom (d : ℝ) (n : ℕ) (b : Bool) := (bit d n).real {b}

theorem atom_true (d : ℝ) (n : ℕ) : atom d n true = prob d n := by
  rw [atom,Measure.real,bit_true,ENNReal.toReal_ofReal (prob_nonneg _ _)]

theorem atom_false (d : ℝ) (n : ℕ) : atom d n false = 1-prob d n := by
  rw [atom,Measure.real,bit_false,ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_le _ _))]

theorem atom_sum (d : ℝ) (n : ℕ) : (∑ b, atom d n b) = 1 := by
  rw [Fintype.sum_bool,atom_true,atom_false,add_sub_cancel]

theorem atom_fixed (d q : ℝ) (T : Finset (Fin n)) (ω : Ω n) :
    (fixed d q T).real {ω} = ∏ e, atom (rate d q T e) n (ω e) := by
  rw [Measure.real,fixed,← Set.univ_pi_singleton ω,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem tensor (d q : ℝ) (T : Finset (Fin n)) (g : Index n → Bool → ℝ) :
    (∫ ω, ∏ e, g e (ω e) ∂fixed d q T) =
      ∏ e, ∑ b, atom (rate d q T e) n b * g e b := by
  rw [integral_fintype Integrable.of_finite,Fintype.prod_sum]
  simp only [smul_eq_mul,atom_fixed,prod_mul_distrib]

def touched (T : Finset (Fin n)) (i : Fin n) : Finset (Index n) :=
  univ.filter fun e => e.1 ∉ T ∧ e.2 ∉ T ∧ (e.1=i ∨ e.2=i)

theorem touched_card (T : Finset (Fin n)) (i : Fin n) :
    (touched T i).card ≤ 2*n := by
  have h : touched T i ⊆ ({i} ×ˢ univ) ∪ (univ ×ˢ {i}) := by
    intro e he
    simpa only [mem_union,mem_product,mem_singleton,mem_univ,true_and,and_true]
      using (mem_filter.mp he).2.2.2
  apply ((card_le_card h).trans (card_union_le _ _)).trans_eq
  simp [two_mul]

theorem common_card (T : Finset (Fin n)) {i j : Fin n} (h : i ≠ j) :
    (touched T i ∩ touched T j).card ≤ 2 := by
  have hs : touched T i ∩ touched T j ⊆ {(i,j),(j,i)} := by
    rintro ⟨x,y⟩ he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    have hi : x=i ∨ y=i := (mem_filter.mp h₁).2.2.2
    have hj : x=j ∨ y=j := (mem_filter.mp h₂).2.2.2
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
  exact (card_le_card hs).trans (by simp [h])

def factor (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (e : Index n) (b : Bool) :=
  if e ∈ touched T i then atom q n b / atom d n b else 1

def likelihood (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (ω : Ω n) :=
  ∏ e, factor d q T i e (ω e)

theorem factor_nn (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (e : Index n) (b : Bool) :
    0 ≤ factor d q T i e b := by
  unfold factor
  split
  · exact div_nonneg measureReal_nonneg measureReal_nonneg
  · exact zero_le_one

theorem like_nn (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (ω : Ω n) :
    0 ≤ likelihood d q T i ω := prod_nonneg (fun _ _ => factor_nn _ _ _ _ _ _)

structure Params (d q : ℝ) (n : ℕ) : Prop where
  hd : 1 < d
  hq : d ≤ q
  hn : q < (n:ℝ)

namespace Params

variable (h : Params d q n)
include h

theorem q_pos : 0 < q := (zero_lt_one.trans h.hd).trans_le h.hq
theorem n_pos : 0 < (n : ℝ) := h.q_pos.trans h.hn

theorem small : prob d n = d/n := prob_eq (zero_lt_one.trans h.hd).le
  (h.hq.trans h.hn.le) (by exact_mod_cast h.n_pos)

theorem large : prob q n = q/n := prob_eq h.q_pos.le h.hn.le (by exact_mod_cast h.n_pos)

theorem pos (b : Bool) : 0 < atom d n b := by
  cases b
  · rw [atom_false,h.small,sub_pos,div_lt_one h.n_pos]
    exact h.hq.trans_lt h.hn
  · rw [atom_true,h.small]
    exact div_pos (zero_lt_one.trans h.hd) h.n_pos

theorem change (T : Finset (Fin n)) (i : Fin n) (e : Index n) (b : Bool) :
    atom (rate d q T e) n b * factor d q T i e b = atom (rate d q (insert i T) e) n b := by
  by_cases ht : e ∈ touched T i
  · obtain ⟨ha,hb,hc⟩ := (mem_filter.mp ht).2
    rw [factor,if_pos ht,rate,if_neg (not_or.mpr ⟨ha,hb⟩),rate,if_pos (by simpa [ha,hb] using hc)]
    exact mul_div_cancel₀ _ (h.pos b).ne'
  rw [factor,if_neg ht,mul_one]
  have he : (e.1 ∈ insert i T ∨ e.2 ∈ insert i T) ↔ (e.1 ∈ T ∨ e.2 ∈ T) := by
    simp only [touched,mem_filter,mem_univ,true_and,mem_insert] at ht ⊢
    tauto
  simp only [rate,he]

theorem density (T : Finset (Fin n)) (i : Fin n) (f : Ω n → ℝ) :
    (∫ ω, likelihood d q T i ω * f ω ∂fixed d q T) = ∫ ω, f ω ∂fixed d q (insert i T) := by
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul,atom_fixed,likelihood,← mul_assoc,← prod_mul_distrib,h.change]

theorem unit_mass (T : Finset (Fin n)) (i : Fin n) :
    (∫ ω, likelihood d q T i ω ∂fixed d q T) = 1 := by
  simpa using h.density T i (fun _ => 1)

end Params
end
end SpectralEdge.Heavy
