module

public import Pattern

/-!
# Nonfunctional words in fixed trace moments

The index set may parameterize a single closed walk or an ordered pair.
The excess estimate only uses that every visited vertex is a source.
If a source has two different successors, there are more occupied
edges than vertices; the total weight of such words is O(1/n).
-/

@[expose] public section

namespace SpectralEdge.TraceLimit
open Bernoulli MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {n : ℕ} {d : ℝ}

def vs (w : α → Fin n) := univ.image w
def es (s : α → α) (w : α → Fin n) := univ.image (fun i => (w i,w (s i)))

def weight (d : ℝ) (s : α → α) (w : α → Fin n) : ℝ :=
  prob d n ^ (es s w).card

omit [Fintype α] in
def Functional (s : α → α) (w : α → Fin n) :=
  ∃ f : Fin n → Fin n, ∀ i, w (s i) = f (w i)

def bad (d : ℝ) (s : α → α) (w : α → Fin n) :=
  if Functional s w then 0 else weight d s w

theorem weight_nonneg (d : ℝ) (s : α → α) (w : α → Fin n) :
    0 ≤ weight d s w := pow_nonneg (prob_nonneg _ _) _

theorem bad_nonneg (d : ℝ) (s : α → α) (w : α → Fin n) :
    0 ≤ bad d s w := by
  unfold bad
  split
  · exact le_rfl
  · exact weight_nonneg _ _ _

theorem vertex_count (s : α → α) (w : α → Fin n) :
    (es s w).image Prod.fst = vs w := by
  simp [es, vs, image_image, Function.comp_def]

theorem vertices_le (s : α → α) (w : α → Fin n) : (vs w).card ≤ (es s w).card := by
  rw [← vertex_count s w]
  exact card_image_le

theorem functional_of_card {s : α → α} {w : α → Fin n}
    (h : (es s w).card ≤ (vs w).card) : Functional s w := by
  have hi := card_image_iff.mp (show ((es s w).image Prod.fst).card = (es s w).card by
    rw [vertex_count s w]; exact le_antisymm (vertices_le s w) h)
  have hf (x : Fin n) : ∃ y : Fin n, ∀ i, w i = x → w (s i) = y := by
    by_cases hx : ∃ j, w j = x
    · obtain ⟨j,rfl⟩ := hx
      refine ⟨w (s j), fun i e => congrArg Prod.snd (hi
        (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (mem_image.mpr ⟨j,mem_univ _,rfl⟩) e)⟩
    · exact ⟨x,fun i e => (hx ⟨i,e⟩).elim⟩
  choose f hf using hf
  exact ⟨f,fun i => hf _ i rfl⟩

theorem rank_le (w : α → Fin n) : (vs w).card ≤ Fintype.card α :=
  card_image_le.trans (card_univ.le)

variable [DecidableEq α]

theorem count_rank (α : Type) [Fintype α] [DecidableEq α] (n m : ℕ) :
    (univ.filter fun w : α → Fin n => (vs w).card = m).card ≤
      m^(Fintype.card α) * n^m := by
  let g (p : (α → Fin m) × (Fin m → Fin n)) : α → Fin n := p.2 ∘ p.1
  have hs : Set.SurjOn g ↑(univ : Finset ((α → Fin m) × (Fin m → Fin n)))
      ↑(univ.filter fun w : α → Fin n => (vs w).card = m) := by
    intro w hw
    have he := (mem_filter.mp hw).2
    let e := Fintype.equivFinOfCardEq (α := ↥(vs w)) ((Fintype.card_coe _).trans he)
    refine ⟨(fun i => e ⟨w i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,
      fun j => (e.symm j).val),mem_univ _,?_⟩
    funext i
    exact congrArg Subtype.val (e.symm_apply_apply _)
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] using card_le_card_of_surjOn g hs

private theorem rank_bound (hd : 0 ≤ d) (hn : 0 < n) (hn' : d ≤ (n:ℝ))
    (s : α → α) (m : ℕ) :
    (∑ w ∈ univ.filter (fun w : α → Fin n => (vs w).card = m), bad d s w) ≤
      (m:ℝ)^(Fintype.card α) * d^(m+1) / n := by
  let S := univ.filter (fun w : α → Fin n => (vs w).card = m)
  have h (w : α → Fin n) (hw : w ∈ S) : bad d s w ≤ prob d n ^ (m+1) := by
    rw [bad]
    split
    · exact pow_nonneg (prob_nonneg _ _) _
    next hf =>
      have he := lt_of_not_ge (mt functional_of_card hf)
      rw [(mem_filter.mp hw).2] at he
      exact pow_le_pow_of_le_one (prob_nonneg _ _) (prob_le _ _) he
  refine (sum_le_card_nsmul S _ _ h).trans ?_
  rw [nsmul_eq_mul]
  have hc : (S.card : ℝ) ≤ (m:ℝ)^(Fintype.card α) * (n:ℝ)^m := by
    exact_mod_cast count_rank α n m
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (prob_nonneg _ _) _)).trans_eq ?_
  rw [prob_eq hd hn' hn, div_pow, pow_succ (n:ℝ)]
  have hne : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem bad_bound (hd : 0 ≤ d) (s : α → α) :
    ∀ᶠ n : ℕ in atTop, (∑ w : α → Fin n, bad d s w) ≤ 1 := by
  let C := ∑ m ∈ range (Fintype.card α + 1), (m:ℝ)^(Fintype.card α) * d^(m+1)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop d),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)] with n hn hn' hc
  have hi : ∀ w ∈ (univ : Finset (α → Fin n)), (vs w).card ∈ range (Fintype.card α + 1) :=
    fun w _ => mem_range.mpr (Nat.lt_succ_of_le (rank_le w))
  rw [← sum_fiberwise_of_maps_to hi]
  refine (sum_le_sum (fun m _ => rank_bound hd hn hn' s m)).trans ?_
  rw [← sum_div]
  exact (div_le_one (by positivity : 0 < (n:ℝ))).mpr hc

end
end SpectralEdge.TraceLimit
