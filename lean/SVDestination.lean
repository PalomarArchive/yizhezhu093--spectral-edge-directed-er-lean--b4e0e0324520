module

public import SVSlide

/-! ## At offset zero the active window controls every set of its size -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset

variable {m n r w : ℕ}

private theorem bottom_sum (f : ℕ → ℝ) (hw : w ≤ n)
    (h : ∀ i j : ℕ, i ≤ j → j < n → f i ≤ f j)
    (I : Finset ℕ) (hi : I.card = w) (hn : ∀ i ∈ I, i < n) :
    ∑ i ∈ I, f i ≤ ∑ i ∈ Ico (n-w) n, f i := by
  let J := Ico (n-w) n
  have hc : I.card = J.card := by rw [hi, show J = _ from rfl, Nat.card_Ico]; omega
  have h₁ : ∑ i ∈ I \ J, f i ≤ ∑ _i ∈ I \ J, f (n-w) := by
    apply sum_le_sum
    intro i hi'
    obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi'
    have hb := hn i hi₁
    have he : i < n-w := lt_of_not_ge fun hz => hi₂ (mem_Ico.mpr ⟨hz,hb⟩)
    have hp : 0 < w := hi ▸ Finset.card_pos.mpr ⟨i,hi₁⟩
    exact h _ _ he.le (by omega)
  have h₂ : ∑ _i ∈ J \ I, f (n-w) ≤ ∑ i ∈ J \ I, f i := by
    apply sum_le_sum
    intro i hi'
    have hh := mem_Ico.mp (mem_sdiff.mp hi').1
    exact h _ _ hh.1 hh.2
  rw [sum_const,card_sdiff_comm hc, ← sum_const] at h₁
  have hb := h₁.trans h₂
  have he : (∑ i ∈ I \ J, f i) + (∑ i ∈ J, f i) =
      (∑ i ∈ J \ I, f i) + ∑ i ∈ I, f i := by
    rw [← sum_union sdiff_disjoint, ← sum_union sdiff_disjoint,
      sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
  change _ ≤ ∑ i ∈ J, f i
  linarith only [hb,he]

theorem destination (M : Mat n n) (hw : w ≤ n) (ha : 0 < active M w 0)
    (I : Finset (Fin n)) (hi : I.card = w) :
    ∑ i ∈ I, -Real.log (Hermitization.singular M i) ≤ cost M w 0 := by
  rw [cost_eq M ha, Nat.sub_zero]
  by_cases hz : w = 0
  · rw [hz] at hi ⊢
    simp [card_eq_zero.mp hi]
  have hp (i : ℕ) (h : i < n) : 0 < singular M i := by
    apply lt_of_lt_of_le _ (singular_antitone M (show i ≤ n-1 by omega))
    exact (window_pos_iff _ _ _).mp ha _ (mem_Ico.mpr (by omega))
  have hs (i j : ℕ) (h : i ≤ j) (hj : j < n) :
      -Real.log (singular M i) ≤ -Real.log (singular M j) :=
    neg_le_neg (Real.log_le_log (hp j hj) (singular_antitone M h))
  have ht := bottom_sum (fun i => -Real.log (singular M i)) hw hs (I.map Fin.valEmbedding)
    (by simp [hi]) (by
      intro i h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact j.isLt)
  simpa only [sum_map, Fin.valEmbedding_apply, singular_fin, sv_square] using ht

theorem active_positive (M : Mat n n) (hd : M.det ≠ 0) (w r : ℕ) : 0 < active M w r := by
  have he := norm_ne_zero_iff.mpr hd
  rw [det_sv] at he
  apply (window_pos_iff _ _ _).mpr
  intro i hi
  let j : Fin n := ⟨i, (mem_Ico.mp hi).2.trans_le (Nat.sub_le _ _)⟩
  have hp := (sv_nonneg M j).lt_of_ne (prod_ne_zero_iff.mp he j (mem_univ _)).symm
  rw [← singular_fin] at hp
  exact hp

theorem destination_of_heq {M : Mat n n} {N : Mat m m} (he : n = m) (he' : HEq M N)
    (hw : w ≤ n) (ha : 0 < active M w 0) (I : Finset (Fin m)) (hi : I.card = w) :
    ∑ i ∈ I, -Real.log (Hermitization.singular N i) ≤ cost M w 0 := by
  subst m
  rw [← eq_of_heq he']
  exact destination M hw ha I hi

end SpectralEdge.SingularUpdate
end
