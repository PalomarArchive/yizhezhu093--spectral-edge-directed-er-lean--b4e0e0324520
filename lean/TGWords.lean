module

public import Neighborhood
public import TreeRadial

/-! ## Finite tree budgets indexed by words -/

@[expose] public section

noncomputable section
namespace SpectralEdge.TreeGreen
open Neighborhood TreeSpace Finset MeasureTheory Filter Topology
variable {m : ℕ} {τ : Ω} {v : Word}

def subtree (τ : Ω) (v : Word) : Ω := fun a => τ (v ++ a.1, a.2)

@[simp] theorem subtree_nil (τ : Ω) : subtree τ [] = τ := by ext; simp [subtree]

@[simp] theorem count_subtree (τ : Ω) (v : Word) (b : Bool) :
    TreeSpace.count b (subtree τ v) = τ (v,b) := by simp [TreeSpace.count, subtree]

theorem branch_subtree (τ : Ω) (v : Word) (a : Letter) :
    branch a (subtree τ v) = subtree τ (v ++ [a]) := by ext; simp [branch, below, subtree]

lemma length_le (h : v ∈ ball τ m) : v.length ≤ m := by
  induction m generalizing v with
  | zero =>
    simp [ball] at h
    simp [h]
  | succ m ih =>
    refine List.reverseRecOn (motive := fun w => w ∈ ball τ (m+1) → w.length ≤ m+1)
      v (by simp) ?_ h
    rintro w ⟨b,i⟩ _ hw
    simpa using ih (mem_snoc.mp hw).1

lemma earlier (h : v ∈ ball τ (m+1)) (hv : v.length ≤ m) : v ∈ ball τ m := by
  induction m generalizing v with
  | zero =>
    simp only [nonpos_iff_eq_zero, List.length_eq_zero_iff] at hv
    rw [hv]
    exact nil_mem _ _
  | succ m ih =>
    refine List.reverseRecOn
      (motive := fun w => w ∈ ball τ (m+2) → w.length ≤ m+1 → w ∈ ball τ (m+1))
      v (fun _ _ => nil_mem _ _) ?_ h hv
    rintro w ⟨b,i⟩ _ hw hv
    have hu := mem_snoc.mp hw
    exact mem_snoc.mpr ⟨ih hu.1 (by simpa using hv), hu.2⟩

def budget (s : Finset Word) (f : Word → ℝ) (w : Word) :=
  ∑ u ∈ s, if w <+: u then f u else 0

@[simp] lemma budget_root (s : Finset Word) (f : Word → ℝ) :
    budget s f [] = ∑ u ∈ s, f u := by simp [budget]

private lemma split_word (u w : Word) (N : Bool → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (if u = w then x else 0) +
      (∑ i ∈ range (N false), if w ++ [(false,i)] <+: u then x else 0) +
      (∑ i ∈ range (N true), if w ++ [(true,i)] <+: u then x else 0) ≤
    if w <+: u then x else 0 := by
  by_cases hw : w <+: u
  · rw [if_pos hw]
    obtain ⟨l,rfl⟩ := hw
    cases l with
    | nil =>
      have hn (a : Letter) : ¬w ++ [a] <+: w := by
        intro h
        simpa using h.length_le
      simp [hn]
    | cons a l =>
      have hiff (b : Bool) (i : ℕ) : w ++ [(b,i)] <+: w ++ a::l ↔ (b,i) = a := by
        simp [List.IsPrefix]
      rcases a with ⟨_|_,j⟩ <;> simp [hiff] <;> split <;> simp [hx]
  · have hn (b : Bool) (i : ℕ) : ¬w ++ [(b,i)] <+: u := by
      rintro ⟨l,rfl⟩
      exact hw ⟨[(b,i)]++l, by simp⟩
    have hne : u ≠ w := fun h => hw (by rw [h])
    simp [hne, hw, hn]

lemma split_budget {s : Finset Word} {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hw : v ∈ s) (N : Bool → ℕ) :
    f v + (∑ i ∈ range (N false), budget s f (v ++ [(false,i)])) +
    (∑ i ∈ range (N true), budget s f (v ++ [(true,i)])) ≤ budget s f v := by
  have h := sum_le_sum (s := s) fun u _ => split_word u v N (hf u)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' _ v, if_pos hw] at h
  unfold budget
  rw [sum_comm (s := range (N false)), sum_comm (s := range (N true))]
  exact h

lemma pay_here {s : Finset Word} {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hw : v ∈ s) : f v ≤ budget s f v := by
  simpa using split_budget hf hw (fun _ => 0)

end SpectralEdge.TreeGreen
end
