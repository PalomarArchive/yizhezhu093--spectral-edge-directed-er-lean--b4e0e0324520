module

public import TracePeriodic

/-! # Trace expansion into closed directed walks -/

@[expose] public section

namespace SpectralEdge.TraceLimit
open Bernoulli MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n k : ℕ}

private def pathTerm (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) (w : Fin k → Fin n) :=
  ∏ j : Fin (k+1), A (Fin.cons (α := fun _ => Fin n) x w j)
    (Fin.snoc (α := fun _ => Fin n) w y j)

private theorem path_succ (A : Matrix (Fin n) (Fin n) ℂ) (x z y : Fin n)
    (w : Fin k → Fin n) :
    pathTerm A x y (Fin.cons z w) = A x z * pathTerm A z y w := by
  rw [pathTerm, ← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem walk_sum (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) (k : ℕ) :
    (A^(k+1)) x y = ∑ w : Fin k → Fin n, pathTerm A x y w := by
  induction k generalizing x with
  | zero =>
    simp [pathTerm]
    exact congrArg (A x) (Fin.snoc_last (α := fun _ : Fin 1 => Fin n) y default).symm
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    rw [ih, mul_sum]
    exact sum_congr rfl fun w _ => (path_succ A x z y w).symm

private theorem successor (x : Fin n) (w : Fin k → Fin n) (i : Fin (k+1)) :
    Fin.cons (α := fun _ => Fin n) x w (step (k+1) i) =
      Fin.snoc (α := fun _ => Fin n) w x i := by
  refine Fin.lastCases ?_ ?_ i
  · simp [step]
  · intro j
    have e : j.castSucc + 1 = j.succ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt j.succ.isLt]
    simp [step,e]

theorem trace_words (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (A^(k+1)).trace = ∑ w : Fin (k+1) → Fin n, ∏ i, A (w i) (w (step (k+1) i)) := by
  rw [Matrix.trace, ← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, walk_sum]
  apply sum_congr rfl
  intro w _
  apply prod_congr rfl
  intro i _
  exact congrArg (A (Fin.cons (α := fun _ => Fin n) x w i)) (successor x w i).symm

def seen (E : Finset (Fin n × Fin n)) (ω : Ω n) : ℝ :=
  (Pattern.constraints E ∅).indicator (fun _ => 1) ω

theorem seen_mean (d : ℝ) (E : Finset (Fin n × Fin n)) :
    (∫ ω, seen E ω ∂law d n) = prob d n ^ E.card := by
  rw [show seen E = (Pattern.constraints E ∅).indicator (1 : Ω n → ℝ) from rfl,
    integral_indicator_one (Set.to_countable _).measurableSet, Pattern.probability d (by simp),
    card_empty, pow_zero,mul_one]

theorem seen_pair (E F : Finset (Fin n × Fin n)) (ω : Ω n) :
    seen E ω * seen F ω = seen (E ∪ F) ω := by
  have he : Pattern.constraints (E ∪ F) ∅ = Pattern.constraints E ∅ ∩ Pattern.constraints F ∅ := by
    ext v
    simp [Pattern.constraints, or_imp, forall_and]
  rw [seen,seen,seen,he]
  simp only [Set.indicator,Set.mem_inter_iff]
  split_ifs <;> first | rfl | simp_all

variable [NeZero k]

def visits (ω : Ω n) (w : Fin k → Fin n) := seen (es (step k) w) ω

def walks (k : ℕ) [NeZero k] (ω : Ω n) := ∑ w : Fin k → Fin n, visits ω w

private theorem prod_visits (ω : Ω n) (w : Fin k → Fin n) :
    (∏ i, matrix ω (w i) (w (step k i))) = ((visits ω w : ℝ) : ℂ) := by
  have he : ω ∈ Pattern.constraints (es (step k) w) ∅ ↔
      ∀ i, ω (w i,w (step k i)) = true := by
    simp [Pattern.constraints, es]
  unfold visits seen
  by_cases h : ∀ i, ω (w i,w (step k i)) = true
  · rw [Set.indicator_of_mem (he.mpr h)]
    simp [matrix,h]
  · rw [Set.indicator_of_notMem (mt he.mp h),Complex.ofReal_zero]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [matrix,hj])

theorem trace_real (ω : Ω n) (l : ℕ) :
    ((matrix ω)^(l+1)).trace = (walks (l+1) ω : ℂ) := by
  rw [trace_words,walks,Complex.ofReal_sum]
  exact sum_congr rfl fun w _ => prod_visits ω w

theorem first_moment (d : ℝ) (k n : ℕ) [NeZero k] :
    (∫ ω, walks k ω ∂law d n) = ∑ w : Fin k → Fin n, weight d (step k) w := by
  unfold walks
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun _ _ => seen_mean d _

theorem second_moment (d : ℝ) (k n : ℕ) [NeZero k] :
    (∫ ω, walks k ω ^2 ∂law d n) =
      ∑ u : Fin k → Fin n, ∑ v : Fin k → Fin n, prob d n ^
        (es (step k) u ∪ es (step k) v).card := by
  unfold walks visits
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, seen_pair]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro u _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun _ _ => seen_mean d _

end
end SpectralEdge.TraceLimit
