module

public import Bernoulli

/-! # Scalar projections with independent signs -/

@[expose] public section

namespace SpectralEdge.SmallBall
open Finset Function
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def signed (v : ι → ℝ) (s : Finset ι) (σ : ι → Bool) : ℝ :=
  ∑ j ∈ s, if σ j then v j else -v j

private theorem step (v : ι → ℝ) (s : Finset ι) {i : ι} (hi : i ∉ s) (f : ℝ → ℝ) :
    2 * ∑ σ, f (signed v (insert i s) σ) =
      ∑ σ, (f (signed v s σ + v i) + f (signed v s σ - v i)) := by
  let flip (σ : ι → Bool) := update σ i (!σ i)
  have hf : Involutive flip := by intro σ; simp [flip]
  have hs : ∀ σ, signed v s (flip σ) = signed v s σ := by
    intro σ
    apply sum_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    rw [show flip σ j = σ j from update_of_ne hji _ _]
  have he := Equiv.sum_comp (Involutive.toPerm _ hf) (fun σ => f (signed v (insert i s) σ))
  change (∑ σ, f (signed v (insert i s) (flip σ))) = _ at he
  have hσ (σ : ι → Bool) : signed v (insert i s) σ =
      (if σ i then v i else -v i) + signed v s σ := sum_insert hi
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [hσ,hσ,hs,show flip σ i = (!σ i) by simp [flip],sub_eq_add_neg]
  cases σ i <;> simp [add_comm]

private theorem sign_moments (v : ι → ℝ) (s : Finset ι) :
    (∑ σ, signed v s σ ^ 2) = (Fintype.card (ι → Bool) : ℝ) * (∑ j ∈ s, v j ^ 2) ∧
    (∑ σ, signed v s σ ^ 4) ≤ 3 * Fintype.card (ι → Bool) * (∑ j ∈ s, v j ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signed]
  | @insert i s hi ih =>
    have h2 := step v s hi (fun x => x ^ 2)
    have h4 := step v s hi (fun x => x ^ 4)
    have e2 (x a : ℝ) : (x+a)^2 + (x-a)^2 = 2*x^2 + 2*a^2 := by ring
    have e4 (x a : ℝ) : (x+a)^4 + (x-a)^4 = 2*x^4 + (12*a^2)*x^2 + 2*a^4 := by ring
    simp only [e2,e4,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,ih.1] at h2 h4
    rw [sum_insert hi]
    constructor
    · linarith
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (ι → Bool)))
        (show 0 ≤ v i ^ 4 by positivity)
      linarith [ih.2]

abbrev Signs (m : ℕ) := (Fin m × Bool) → Bool

variable {m : ℕ}

def flatten (y : Fin m → ℂ) (i : Fin m × Bool) : ℝ :=
  if i.2 then (y i.1).re else (y i.1).im

def project (σ : Signs m) (y : Fin m → ℂ) : ℝ := signed (flatten y) univ σ

theorem moments (y : Fin m → ℂ) :
    (∑ σ, project σ y ^ 2) = (Fintype.card (Signs m) : ℝ) * (∑ j, Complex.normSq (y j)) ∧
    (∑ σ, project σ y ^ 4) ≤ 3 * Fintype.card (Signs m) * (∑ j, Complex.normSq (y j)) ^ 2 := by
  have he : (∑ i, flatten y i ^ 2) = ∑ j, Complex.normSq (y j) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    simp [Fintype.sum_bool,flatten,Complex.normSq_apply,sq,add_comm]
  rw [← he]
  exact sign_moments (flatten y) univ


theorem project_shift {n : ℕ} (σ : Signs m) (z : Fin m → ℂ) (v : Fin n → Fin m → ℂ)
    (I : Finset (Fin n)) (ω : Fin n → Bool) :
    project σ (fun j => z j + ∑ i ∈ I, if ω i then v i j else 0) =
      project σ z + ∑ i, if ω i then (if i ∈ I then project σ (v i) else 0) else 0 := by
  have ha (x y : Fin m → ℂ) : project σ (x + y) = project σ x + project σ y := by
    unfold project signed
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [flatten,Pi.add_apply,Complex.add_re,Complex.add_im]
    split_ifs <;> ring
  have h0 : project σ 0 = 0 := by simp [project,signed,flatten]
  have hsum (s : Finset (Fin n)) (w : Fin n → Fin m → ℂ) :
      project σ (∑ i ∈ s, w i) = ∑ i ∈ s, project σ (w i) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,ha,ih]
  have he : (fun j => z j + ∑ i ∈ I, if ω i then v i j else 0) =
      z + ∑ i, if ω i then (if i ∈ I then v i else 0) else 0 := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    rw [← Finset.sum_subset (subset_univ I) (f := fun i =>
      (if ω i then (if i ∈ I then v i else 0) else 0) j)
      (fun i _ hi => by simp [hi])]
    refine sum_congr rfl fun i hi => ?_
    cases ω i <;> simp [hi]
  rw [he,ha,hsum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [h0]

private theorem quartic {b E : ℝ} (hb : 0 < b) (hE : b^2 ≤ E) (x : ℝ) :
    8 * E * x^2 ≤ 2 * E^2 + x^4 + 16 * E^2 *
      ((if b/2 ≤ x then 1 else 0) + (if b/2 ≤ -x then 1 else 0)) := by
  have h := sq_nonneg (x^2 - 4*E)
  split_ifs with h₁ h₂ h₃
  · nlinarith [sq_nonneg E]
  · nlinarith [sq_nonneg E]
  · nlinarith [sq_nonneg E]
  · have hx : x^2 ≤ E/4 := by
      nlinarith [mul_nonneg (show 0 ≤ b/2 - x by linarith) (show 0 ≤ b/2 + x by linarith)]
    have hE' := le_trans (sq_nonneg _) hE
    nlinarith [mul_nonneg hE' (sub_nonneg.mpr hx),show 0 ≤ x^4 by positivity]

/-- At least 1/16 of the sign vectors project a large vector to a large positive number. -/
theorem project_large {b : ℝ} (hb : 0 < b) (y : Fin m → ℂ)
    (hy : b^2 ≤ ∑ j, Complex.normSq (y j)) :
    (Fintype.card (Signs m) : ℝ) / 16 ≤
      ∑ σ, if b/2 ≤ project σ y then (1 : ℝ) else 0 := by
  let neg (σ : Signs m) := fun i => !σ i
  have hh : Involutive neg := by intro σ; funext i; simp [neg]
  have he (σ : Signs m) : project (neg σ) y = -project σ y := by
    unfold project signed
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [neg]
    by_cases hi : σ i = true
    · simp [hi]
    · simp [show σ i = false by simpa using hi]
  have hn := Equiv.sum_comp (Involutive.toPerm _ hh)
    (fun σ => if b/2 ≤ project σ y then (1 : ℝ) else 0)
  change (∑ σ, if b/2 ≤ project (neg σ) y then (1 : ℝ) else 0) = _ at hn
  simp_rw [he] at hn
  have hc := sum_le_sum (s := univ) (fun σ _ => quartic hb hy (project σ y))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,(moments y).1,hn] at hc
  have hE : 0 < ∑ j, Complex.normSq (y j) := lt_of_lt_of_le (by positivity) hy
  apply le_of_mul_le_mul_left _ (show 0 < (∑ j, Complex.normSq (y j))^2 by positivity)
  linarith [(moments y).2,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Signs m)))
    (sq_nonneg (∑ j, Complex.normSq (y j)))]

end
end SpectralEdge.SmallBall
