module

public import BitAverage

/-!
# A Bernoulli bounded differences estimate

For a function whose change on flipping one bit is at most c, averaging
over that bit drops the second moment by at most p(1-p)c². The averaging
does not increase the flip bound on the remaining coordinates.
-/

@[expose] public section

namespace SpectralEdge.BitAverage
open Bernoulli Function MeasureTheory Finset
noncomputable section

variable {n : ℕ} {c : ℝ} {f : Ω n → ℝ}

def Flip (c : ℝ) (f : Ω n → ℝ) : Prop :=
  ∀ (e : Index n) (ω σ : Ω n), (∀ j, j ≠ e → ω j = σ j) → |f ω - f σ| ≤ c

def Depends (s : Finset (Index n)) (f : Ω n → ℝ) : Prop :=
  ∀ (ω σ : Ω n), (∀ j ∈ s, ω j = σ j) → f ω = f σ

theorem flip_avg (d : ℝ) (e : Index n) (hf : Flip c f) : Flip c (average d e f) := by
  intro j ω σ h
  have hb (b : Bool) : |f (update ω e b) - f (update σ e b)| ≤ c := by
    apply hf j
    intro k hk
    by_cases hke : k = e
    · subst k
      simp
    · rw [update_of_ne hke,update_of_ne hke,h k hk]
  have hp := prob_nonneg d n
  have hq := sub_nonneg.mpr (prob_le d n)
  rw [average_eq,average_eq,add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hb true) hp)
    (mul_le_mul_of_nonneg_left (hb false) hq)).trans_eq (by ring)

theorem depends_avg (d : ℝ) (e : Index n) {s : Finset (Index n)}
    (hf : Depends (insert e s) f) : Depends s (average d e f) := by
  intro ω σ h
  have h₁ (b : Bool) : f (update ω e b) = f (update σ e b) := by
    apply hf
    intro j hj
    by_cases hje : j = e
    · subst j
      simp
    · rw [update_of_ne hje,update_of_ne hje]
      exact h j ((mem_insert.mp hj).resolve_left hje)
  rw [average_eq,average_eq,h₁,h₁]

theorem drop (d : ℝ) (e : Index n) (hf : Flip c f) :
    (∫ ω, f ω ^2 ∂law d n) ≤ (∫ ω, average d e f ω ^2 ∂law d n) + prob d n * c^2 := by
  have h (ω : Ω n) :
      average d e (fun σ => f σ ^2) ω ≤ average d e f ω ^2 + prob d n * c^2 := by
    let x := f (update ω e true)
    let y := f (update ω e false)
    have hb : |x-y| ≤ c := by
      apply hf e
      intro k hk
      rw [update_of_ne hk,update_of_ne hk]
    have hs : (x-y)^2 ≤ c^2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb _)
    have hp := prob_nonneg d n
    have h₁ : prob d n * (1 - prob d n) * (x-y)^2 ≤ prob d n * c^2 :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp
        (sub_le_self _ hp)) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hs hp)
    rw [average_eq,average_eq]
    change prob d n * x^2 + (1-prob d n) * y^2 ≤
      (prob d n * x + (1-prob d n) * y)^2 + prob d n * c^2
    linarith only [h₁]
  have hi := integral_mono (μ := law d n) Integrable.of_finite Integrable.of_finite h
  rw [mean_same,integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at hi
  exact hi

theorem bound (d : ℝ) (s : Finset (Index n)) (hf : Flip c f) (hs : Depends s f) :
    (∫ ω, f ω ^2 ∂law d n) ≤ (∫ ω, f ω ∂law d n)^2 + s.card * prob d n * c^2 := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f (fun _ => false) :=
      funext fun ω => hs ω _ (by simp)
    rw [he]
    simp
  | @insert e s he ih =>
    have h := ih (flip_avg d e hf) (depends_avg d e hs)
    rw [mean_same] at h
    refine (drop d e hf).trans ((add_le_add_left h _).trans_eq ?_)
    rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    ring

theorem variance (d : ℝ) (hf : Flip c f) :
    (∫ ω, (f ω - (∫ σ, f σ ∂law d n))^2 ∂law d n) ≤
      (n:ℝ)^2 * prob d n * c^2 := by
  have h := bound d univ hf (fun ω σ ht => congrArg f (funext fun j => ht j (mem_univ _)))
  rw [card_univ,show Fintype.card (Index n) = n*n by simp [Index],Nat.cast_mul] at h
  simp_rw [sub_sq]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const,
    integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith only [h]

end
end SpectralEdge.BitAverage
