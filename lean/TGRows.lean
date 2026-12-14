module

public import TGWords
public import LocalGreen

/-! ## Restriction of an actual finite resolvent column to the matched ball -/

@[expose] public section

noncomputable section
namespace SpectralEdge.TreeGreen
open Neighborhood TreeSpace Finset Matrix BlockGreen
open scoped ComplexConjugate

variable {n m : ℕ} {ω : Bernoulli.Ω n} {τ : Ω} {ℓ : Word → Fin n}
  {i : Fin n} {η : ℝ} {z : ℂ} {v : Word}

def copyAt (s : Bool) (i : Fin n) : Doubled n := if s then Sum.inr i else Sum.inl i

def phase (z : ℂ) (s : Bool) := if s then conj z else z

def which (v : Word) (b : Bool) := if b then !(active v) else active v

def column (ω : Bernoulli.Ω n) (i : Fin n) (η : ℝ) (z : ℂ) (x : Doubled n) :=
  G (Bernoulli.matrix ω - z • 1) η x (Sum.inl i)

def coord (ℓ : Word → Fin n) (g : Doubled n → ℂ) (v : Word) (b : Bool) :=
  g (copyAt (which v b) (ℓ v))

lemma column_row (he : 0 < η) (ω : Bernoulli.Ω n) (i j : Fin n) (z : ℂ)
    (s : Bool) :
    let g := column ω i η z;
    -Complex.I*(η:ℂ)*g (copyAt s j) - phase z s*g (copyAt (!s) j)
      + (∑ x : Fin n, if ω (if s then (x,j) else (j,x)) then g (copyAt (!s) x) else 0) =
    if copyAt s j = Sum.inl i then 1 else 0 := by
  have h := congrFun (congrFun (mul_G (Bernoulli.matrix ω - z • 1) he)
    (copyAt s j)) (Sum.inl i)
  rw [base, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.one_apply] at h
  cases s <;> simp [H, copyAt, phase, Matrix.one_apply, Bernoulli.matrix, Matrix.fromBlocks,
    Complex.star_def, sub_mul, sum_sub_distrib, ite_mul, column] at h ⊢ <;>
    linear_combination h

lemma actual_row (he : 0 < η) (ω : Bernoulli.Ω n) (i : Fin n) (z : ℂ)
    (ℓ : Word → Fin n) (v : Word) (b : Bool) :
    let g := column ω i η z;
    -Complex.I*(η:ℂ)*coord ℓ g v b - phase z (which v b)*coord ℓ g v (!b)
      + (∑ x : Fin n, if ω (arc v b (ℓ v) x) then g (copyAt (!(which v b)) x) else 0) =
    if copyAt (which v b) (ℓ v) = Sum.inl i then 1 else 0 := by
  have h := column_row he ω i (ℓ v) z (which v b)
  cases b <;> cases ha : active v <;> simpa [coord, which, arc, ha] using h

variable (h : Match m i ω τ ℓ)
include h

lemma children_distinct (hv : v ∈ ball τ m) (b : Bool) :
    Set.InjOn (fun j => ℓ (v ++ [(b,j)])) ↑(range (τ (v,b))) := by
  intro j hj k hk h'
  have h1 := h.inj (mem_snoc.mpr ⟨hv,mem_range.mp hj⟩)
    (mem_snoc.mpr ⟨hv,mem_range.mp hk⟩) h'
  exact congrArg Prod.snd (snoc_eq.mp h1).2

lemma children_sum (hv : v ∈ ball τ m) (b : Bool) (g : Doubled n → ℂ) :
    (∑ x ∈ (range (τ (v,b))).image (fun j => ℓ (v ++ [(b,j)])),
      g (copyAt (!(which v b)) x)) =
    ∑ j ∈ range (τ (v,b)), coord ℓ g (v ++ [(b,j)]) false := by
  rw [sum_image (children_distinct h hv b)]
  apply sum_congr rfl
  intro j _
  cases b <;> simp [coord, which, active_snoc]

lemma no_parent (hv : v ∈ ball τ m) (b : Bool) (g : Doubled n → ℂ)
    (hp : ∀ x, ¬Parent ℓ v b x) :
    (∑ x : Fin n, if ω (arc v b (ℓ v) x) then g (copyAt (!(which v b)) x) else 0) =
    ∑ j ∈ range (τ (v,b)), coord ℓ g (v ++ [(b,j)]) false := by
  rw [← sum_filter, ← children_sum h hv b]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, h.neighbors v hv, hp, false_or,
    mem_image, mem_range]

lemma has_parent {a : Letter} (hv : v ++ [a] ∈ ball τ m) (g : Doubled n → ℂ) :
    let u := v ++ [a]
    (∑ x : Fin n, if ω (arc u false (ℓ u) x) then g (copyAt (!(which u false)) x) else 0) =
    coord ℓ g v a.1 +
    ∑ j ∈ range (τ (u,false)), coord ℓ g (u ++ [(false,j)]) false := by
  let u := v ++ [a]
  have hp (x : Fin n) : Parent ℓ u false x ↔ ℓ v = x := by
    simp [Parent, u, snoc_eq]
  have hs : (univ.filter fun x => ω (arc u false (ℓ u) x)) =
      insert (ℓ v) ((range (τ (u,false))).image (fun j => ℓ (u ++ [(false,j)]))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, h.neighbors u hv, hp, mem_insert,
      mem_image, mem_range, eq_comm (a := ℓ v)]
  have hn : ℓ v ∉ ((range (τ (u,false))).image (fun j => ℓ (u ++ [(false,j)]))) := by
    intro hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx
    have he' := h.inj (mem_snoc.mpr ⟨hv,mem_range.mp hj⟩)
      (ball_mono τ (Nat.le_succ _) (parent_mem hv)) he
    have := congrArg List.length he'
    simp [u] at this
  dsimp only
  rw [← sum_filter, hs, sum_insert hn, children_sum h hv false]
  have ha : (!(which (v ++ [a]) false)) = which v a.1 := by
    cases ha : a.1 <;> simp [which, active_snoc, ha]
  rw [ha]
  rfl

omit h in
structure Rows (τ : Ω) (a : Word → Bool → ℂ) (v : Word) (η : ℝ) (z p f : ℂ) : Prop where
  first : -Complex.I*(η:ℂ)*a v false - z*a v true + p +
    ∑ j ∈ range (τ (v,false)), a (v ++ [(false,j)]) false = f
  second : -Complex.I*(η:ℂ)*a v true - conj z*a v false + 0 +
    ∑ j ∈ range (τ (v,true)), a (v ++ [(true,j)]) false = 0

theorem rows_root (he : 0 < η) (z : ℂ) :
    Rows τ (coord ℓ (column ω i η z)) [] η z 0 1 := by
  have hf := actual_row he ω i z ℓ [] false
  have ht := actual_row he ω i z ℓ [] true
  dsimp only at hf ht
  rw [no_parent h (nil_mem τ m) false _ (by simp [Parent])] at hf
  rw [no_parent h (nil_mem τ m) true _ (by simp [Parent])] at ht
  constructor
  · simpa only [which, Bool.false_eq_true, ↓reduceIte, active_nil, phase, copyAt, h.root,
      add_zero, Bool.not_false] using hf
  · simpa only [which, Bool.false_eq_true, ↓reduceIte, active_nil, phase, copyAt, h.root,
      add_zero, Bool.not_false, Bool.not_true, reduceCtorEq] using ht

theorem rows_child (he : 0 < η) (z : ℂ) {a : Letter} (hv : v++[a] ∈ ball τ m) :
    Rows τ (coord ℓ (column ω i η z)) (v++[a]) η (phase z (active (v++[a])))
      (coord ℓ (column ω i η z) v a.1) 0 := by
  have hf := actual_row he ω i z ℓ (v++[a]) false
  have ht := actual_row he ω i z ℓ (v++[a]) true
  dsimp only at hf ht
  rw [has_parent h hv] at hf
  rw [no_parent h hv true _ (by simp [Parent])] at ht
  have hn : ℓ (v++[a]) ≠ i := by
    intro hi
    have := h.inj (ball_mono τ (Nat.le_succ _) hv) (nil_mem τ _) (hi.trans h.root.symm)
    simp at this
  have hne (s : Bool) : copyAt s (ℓ (v++[a])) ≠ Sum.inl i := by
    cases s <;> simp [copyAt, hn]
  have hconj : phase z (which (v++[a]) true) = conj (phase z (active (v++[a]))) := by
    cases ha : active (v++[a]) <;> simp [which, ha, phase]
  rw [if_neg (hne _), ← add_assoc] at hf
  rw [if_neg (hne _), hconj] at ht
  exact ⟨hf, by simpa only [add_zero, Bool.not_true] using ht⟩

theorem energy_le (he : 0 < η) (z : ℂ) :
    let a := coord ℓ (column ω i η z)
    (∑ v ∈ ball τ (m+1), (‖a v false‖^2 + ‖a v true‖^2)) ≤ 1/η^2 := by
  let g := column ω i η z
  let f (j : Fin n) := ‖g (Sum.inl j)‖^2 + ‖g (Sum.inr j)‖^2
  have heq (v : Word) : ‖coord ℓ g v false‖^2 + ‖coord ℓ g v true‖^2 = f (ℓ v) := by
    cases hv : active v <;> simp [coord, which, copyAt, hv, f, add_comm]
  change (∑ v ∈ ball τ (m+1),
    (‖coord ℓ g v false‖^2 + ‖coord ℓ g v true‖^2)) ≤ 1/η^2
  simp_rw [heq]
  rw [← sum_image h.inj]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => show 0 ≤ f j by unfold f; positivity)).trans
  have hc := LocalGreen.column_energy (Bernoulli.matrix ω - z • 1) he (Sum.inl i)
  rw [Fintype.sum_sum_type] at hc
  unfold f
  rw [sum_add_distrib]
  exact hc

end SpectralEdge.TreeGreen
end
