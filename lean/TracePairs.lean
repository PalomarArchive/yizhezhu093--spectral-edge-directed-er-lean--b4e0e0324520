module

public import TraceMean

/-!
# Pairs of closed walks

When two words have a common edge and each source in their union
has a unique successor, one word is a cyclic shift of the other.
All other intersecting pairs are charged to the excess estimate.
-/

@[expose] public section

namespace SpectralEdge.TraceLimit
open Bernoulli MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

variable {k n : ℕ} [NeZero k]

def both (k : ℕ) [NeZero k] : Fin k ⊕ Fin k → Fin k ⊕ Fin k :=
  Sum.map (step k) (step k)

def join (u v : Fin k → Fin n) : Fin k ⊕ Fin k → Fin n := Sum.elim u v

def joinEquiv (k n : ℕ) :
    ((Fin k → Fin n) × (Fin k → Fin n)) ≃ (Fin k ⊕ Fin k → Fin n) where
  toFun p := Sum.elim p.1 p.2
  invFun w := (fun i => w (.inl i),fun i => w (.inr i))
  left_inv _ := rfl
  right_inv w := by funext i; cases i <;> rfl

theorem union_edges (u v : Fin k → Fin n) :
    es (both k) (join u v) = es (step k) u ∪ es (step k) v := by
  ext e
  simp only [es,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

def shifts (u : Fin k → Fin n) := univ.image (fun j : Fin k => fun t => u (j+t))

omit [NeZero k] in
theorem shift_count (u : Fin k → Fin n) : (shifts u).card ≤ k :=
  card_image_le.trans (by simp)

theorem shared {u v : Fin k → Fin n} (hf : Functional (both k) (join u v))
    (hi : ¬ Disjoint (es (step k) u) (es (step k) v)) : v ∈ shifts u := by
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hi
  obtain ⟨i,rfl⟩ := (show ∃ i, (u i,u (step k i)) = e by simpa [es] using he)
  obtain ⟨j,_,hj⟩ := mem_image.mp he'
  have heq : v j = u i := congrArg Prod.fst hj
  obtain ⟨f,h⟩ := hf
  have hu : ∀ a, u (step k a) = f (u a) := fun a => h (.inl a)
  have hv : ∀ a, v (step k a) = f (v a) := fun a => h (.inr a)
  refine mem_image.mpr ⟨i-j,mem_univ _,?_⟩
  funext t
  have ht := (trajectory hu i (t-j).val).trans
    ((congrArg (f^[(t-j).val]) heq.symm).trans (trajectory hv j (t-j).val).symm)
  rw [nat_fin, add_sub_cancel, show i+(t-j) = i-j+t by abel] at ht
  exact ht

theorem joint_bound (d : ℝ) (u v : Fin k → Fin n) :
    prob d n ^ (es (step k) u ∪ es (step k) v).card ≤
      weight d (step k) u * weight d (step k) v +
      (if v ∈ shifts u then weight d (step k) u else 0) +
      bad d (both k) (join u v) := by
  have h₁ := weight_nonneg d (step k) u
  have h₂ := weight_nonneg d (step k) v
  have hp := mul_nonneg h₁ h₂
  have hq : 0 ≤ (if v ∈ shifts u then weight d (step k) u else 0) := by
    split
    · exact h₁
    · exact le_rfl
  by_cases hf : Functional (both k) (join u v)
  · refine le_add_of_le_of_nonneg ?_ (bad_nonneg _ _ _)
    by_cases hi : Disjoint (es (step k) u) (es (step k) v)
    · rw [card_union_of_disjoint hi,pow_add]
      exact le_add_of_nonneg_right hq
    · rw [if_pos (shared hf hi)]
      apply le_add_of_nonneg_of_le hp
      exact pow_le_pow_of_le_one (prob_nonneg _ _) (prob_le _ _)
        (card_le_card subset_union_left)
  · rw [bad,if_neg hf]
    refine le_add_of_nonneg_of_le (add_nonneg hp hq) ?_
    rw [weight,union_edges]

end
end SpectralEdge.TraceLimit
