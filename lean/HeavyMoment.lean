module

public import HeavyLaw

/-!
# Fractional likelihood and the pair overlap

The second moment of a single row-column likelihood can be too large.
Its three-halves moment suffices for truncation. For two different
vertices the second mixed moment involves only two exceptional entries.
-/

@[expose] public section

namespace SpectralEdge.Heavy
open Bernoulli MeasureTheory Finset
noncomputable section

variable {n : ℕ} {d q : ℝ}

private theorem product_bound (d q : ℝ) (T : Finset (Fin n)) (g : Index n → Bool → ℝ)
    (hg : ∀ e b, 0 ≤ g e b) (S : Finset (Index n)) (B : ℝ)
    (hb : ∀ e, (∑ b, atom (rate d q T e) n b * g e b) ≤ if e ∈ S then B else 1) :
    (∫ ω, ∏ e, g e (ω e) ∂fixed d q T) ≤ B^S.card := by
  rw [tensor]
  refine (Finset.prod_le_prod₀ (fun e _ => sum_nonneg fun b _ =>
    mul_nonneg (show 0 ≤ atom _ n b from measureReal_nonneg) (hg e b)) (fun e _ => hb e)).trans_eq ?_
  rw [← prod_filter, show univ.filter (fun e => e ∈ S) = S by ext; simp,prod_const]

private theorem sqrt_like (d q : ℝ) (T : Finset (Fin n)) (i : Fin n) (ω : Ω n) :
    Real.sqrt (likelihood d q T i ω) = ∏ e, Real.sqrt (factor d q T i e (ω e)) := by
  apply (Real.sqrt_eq_iff_eq_sq (like_nn _ _ _ _ _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)).mpr
  rw [← prod_pow]
  exact prod_congr rfl fun _ _ => (Real.sq_sqrt (factor_nn _ _ _ _ _ _)).symm

namespace Params
variable (h : Params d q n)
include h

private theorem ratio_one : atom q n true / atom d n true ≤ q := by
  rw [atom_true,atom_true,h.large,h.small,div_div_div_cancel_right₀ h.n_pos.ne']
  exact div_le_self h.q_pos.le h.hd.le

private theorem ratio_zero : atom q n false / atom d n false ≤ 1 := by
  rw [div_le_one (h.pos _),atom_false,atom_false,h.large,h.small]
  exact sub_le_sub_left (div_le_div_of_nonneg_right h.hq h.n_pos.le) _

private theorem factor_bound (T : Finset (Fin n)) (i : Fin n) (e : Index n)
    {g : ℝ → ℝ} (hg : Monotone g) (h1 : g 1 = 1) :
    (∑ b, atom q n b * g (factor d q T i e b)) ≤ 1 + q/n * g q := by
  rw [Fintype.sum_bool,atom_true,h.large]
  have ha : factor d q T i e true ≤ q := by
    rw [factor]
    split
    · exact h.ratio_one
    · exact h.hd.le.trans h.hq
  have hb : factor d q T i e false ≤ 1 := by
    rw [factor]
    split
    · exact h.ratio_zero
    · exact le_rfl
  have hh : atom q n false ≤ 1 := by
    rw [atom_false]; exact sub_le_self _ (prob_nonneg _ _)
  rw [add_comm 1]
  refine add_le_add (mul_le_mul_of_nonneg_left (hg ha) (div_nonneg h.q_pos.le h.n_pos.le)) ?_
  exact (mul_le_of_le_one_right measureReal_nonneg ((hg hb).trans_eq h1)).trans hh

theorem fractional (T : Finset (Fin n)) (i : Fin n) :
    (∫ ω, likelihood d q T i ω * Real.sqrt (likelihood d q T i ω) ∂fixed d q T) ≤
      Real.exp (2*q*Real.sqrt q) := by
  let g := fun e b => Real.sqrt (factor d q T i e b)
  have he : (∫ ω, likelihood d q T i ω * Real.sqrt (likelihood d q T i ω) ∂fixed d q T) =
      ∫ ω, ∏ e, g e (ω e) ∂fixed d q (insert i T) := by
    rw [h.density T i (fun ω => Real.sqrt (likelihood d q T i ω))]
    simp_rw [sqrt_like]
    rfl
  rw [he]
  let a := q/n * Real.sqrt q
  have ha : 0 ≤ a := mul_nonneg (div_nonneg h.q_pos.le h.n_pos.le) (Real.sqrt_nonneg _)
  refine (product_bound d q _ g (fun _ _ => Real.sqrt_nonneg _) (touched T i)
    (1+a) ?_).trans ?_
  rotate_left
  · refine (pow_le_pow_right₀ (le_add_of_nonneg_right ha) (touched_card T i)).trans ?_
    have he' := Real.add_one_le_exp a
    rw [add_comm] at he'
    refine (pow_le_pow_left₀ (by linarith) he' (2*n)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [a]
    push_cast
    have hn := h.n_pos.ne'
    field_simp
  · intro e
    by_cases ht : e ∈ touched T i
    · have hs := (mem_filter.mp ht).2.2.2
      have hr : rate d q (insert i T) e = q := by
        unfold rate
        simp only [mem_insert]
        exact if_pos (by tauto)
      rw [if_pos ht,hr]
      exact h.factor_bound T i e (g := Real.sqrt) (fun _ _ h' => Real.sqrt_le_sqrt h')
        Real.sqrt_one
    · simp [ht,g,factor,atom_true,atom_false]

theorem overlap (T : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (∫ ω, likelihood d q T i ω * likelihood d q T j ω ∂fixed d q T) ≤
      (1 + q^2/n)^2 := by
  rw [h.density T i (likelihood d q T j)]
  refine (product_bound d q _ (factor d q T j) (factor_nn d q T j) (touched T i ∩ touched T j)
    (1+q^2/n) ?_).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
      (common_card T hij))
  intro e
  by_cases ht : e ∈ touched T j
  · obtain ⟨ha,hb,_⟩ := (mem_filter.mp ht).2
    by_cases hi : e ∈ touched T i
    · have hs := (mem_filter.mp hi).2.2.2
      have hr : rate d q (insert i T) e = q := by
        unfold rate
        simp only [mem_insert]
        exact if_pos (by tauto)
      rw [if_pos (mem_inter.mpr ⟨hi,ht⟩),hr, sq q,mul_div_right_comm]
      exact h.factor_bound T j e (g := id) monotone_id rfl
    · have hr : rate d q (insert i T) e = rate d q T e := by
        have hs : ¬(e.1 = i ∨ e.2 = i) := fun h' => hi (mem_filter.mpr ⟨mem_univ _,ha,hb,h'⟩)
        simp [rate,ha,hb,hs]
      rw [hr,if_neg (fun h' => hi (mem_inter.mp h').1)]
      simp_rw [h.change,atom_sum]
      exact le_rfl
  · simp [ht,factor,atom_true,atom_false]

end Params
end
end SpectralEdge.Heavy
