module

public import Variation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
## Section 6.5: entropy on a probability simplex

Only strictly positive competitors are necessary for the two comparisons
in this formalization. The scalar function H need not be concave.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Variation
open Real Finset Set

variable {ι : Type*} [Fintype ι]

/-- A weighted sum of squares on the tangent space. Keeping just the i-th
summand gives the estimate used for the Hessian of the sum of H. -/
theorem tangent_coordinate (x w : ι → ℝ) (pos : ∀ i, 0 < x i)
    (lt : ∀ i, x i < 1) (total : ∑ i, x i = 1) (tangent : ∑ i, w i = 0) (i : ι) :
    w i ^ 2 / (1 - x i) ≤ x i * ∑ j, w j ^ 2 / x j := by
  let v (j : ι) := ((1-x i)*w j + w i*x j)^2 / x j
  have hsingle : v i ≤ ∑ j, v j :=
    single_le_sum (f := v) (fun j _ => div_nonneg (sq_nonneg _) (pos j).le) (mem_univ i)
  have hi : v i = (w i)^2 / x i := by unfold v; ring
  have he (j) : v j = (1-x i)^2*(w j^2/x j) +
      2*(1-x i)*w i*w j + w i^2*x j := by
    unfold v
    field_simp [(pos j).ne']
    ring
  rw [hi] at hsingle
  simp_rw [he] at hsingle
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, tangent,
    total, mul_zero, add_zero, mul_one] at hsingle
  have h := (div_le_iff₀ (pos i)).mp hsingle
  apply (div_le_iff₀ (sub_pos.mpr (lt i))).mpr
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt i))
  linarith only [h]

theorem simplex_hessian (x w : ι → ℝ) (pos : ∀ i, 0 < x i)
    (lt : ∀ i, x i < 1) (total : ∑ i, x i = 1) (tangent : ∑ i, w i = 0) :
    ∑ i, (w i ^ 2 / (1-x i) - w i ^ 2 / x i) ≤ 0 := by
  have h := sum_le_sum (s := univ) fun i _ => tangent_coordinate x w pos lt total tangent i
  rw [← sum_mul, total, one_mul] at h
  rwa [sum_sub_distrib, sub_nonpos]

def dH (x : ℝ) := -2 - log x - log (1-x)

lemma H_deriv {f : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt f v t)
    (hp : 0 < f t) (hl : f t < 1) :
    HasDerivAt (fun z => H (f z)) (dH (f t)*v) t := by
  have hc := h.const_sub (1:ℝ)
  have hd := (hc.mul (hc.log (sub_pos.mpr hl).ne')).sub (h.mul (h.log hp.ne'))
  have hfun : (fun z => H (f z)) = (fun x => 1 - f x) * (fun y => log (1 - f y)) - f * (fun y => log (f y)) := by
    ext z; simp [H]
  rw [hfun]
  convert hd using 1
  unfold dH
  field_simp [hp.ne', (sub_pos.mpr hl).ne']
  ring

lemma dH_deriv {f : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt f v t)
    (hp : 0 < f t) (hl : f t < 1) :
    HasDerivAt (fun z => dH (f z)*v) (v^2 / (1-f t) - v^2 / f t) t := by
  have hd := (((h.log hp.ne').const_sub (-2:ℝ)).sub
    ((h.const_sub (1:ℝ)).log (sub_pos.mpr hl).ne')).mul_const v
  have hfun : (fun z => dH (f z) * v) = fun y => ((-2 - log (f y)) - log (1 - f y)) * v := by
    ext y; simp [dH]
  rw [hfun]
  convert hd using 1
  ring

theorem tangent_of_second (f g h : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, h t ≤ 0) :
    f 1 - f 0 ≤ g 0 := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have sub : Icc (0:ℝ) c ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hc.2.le
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope g h hc.1
    (fun t ht => (hg t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (sub (Ioo_subset_Icc_self ht)))
  have hk := hn z (sub (Ioo_subset_Icc_self hz))
  rw [hz', div_le_iff₀ (sub_pos.mpr hc.1), zero_mul, sub_nonpos] at hk
  simpa only [he, sub_zero, div_one] using hk

theorem simplex_tangent (x y : ι → ℝ)
    (xp : ∀ i, 0 < x i) (xl : ∀ i, x i < 1) (xs : ∑ i, x i = 1)
    (yp : ∀ i, 0 < y i) (yl : ∀ i, y i < 1) (ys : ∑ i, y i = 1) :
    0 ≤ ∑ i, remainder (x i) (y i) := by
  let v := fun i => y i - x i
  let z := fun (t : ℝ) i => x i + t*v i
  have hv : ∑ i, v i = 0 := by simp [v, sum_sub_distrib, xs, ys]
  have hz (t : ℝ) : ∑ i, z t i = 1 := by
    simp only [z, sum_add_distrib, ← mul_sum, hv, xs, mul_zero, add_zero]
  have interior (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : ι) :
      0 < z t i ∧ z t i < 1 := by
    dsimp [z, v]
    rcases ht with ⟨ht0, ht1⟩
    rcases le_total (y i) (x i) with h | h
    · constructor <;> nlinarith [yp i, xl i]
    · constructor <;> nlinarith [xp i, yl i]
  have dz (t : ℝ) (i : ι) : HasDerivAt (fun r => z r i) (v i) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (v i)).const_add (x i))
  have h := tangent_of_second
    (fun t => ∑ i, H (z t i)) (fun t => ∑ i, dH (z t i) * v i)
    (fun t => ∑ i, (v i ^ 2 / (1-z t i) - v i ^ 2 / z t i))
    (fun t ht => HasDerivAt.fun_sum
      (fun i _ => H_deriv (dz t i) (interior t ht i).1 (interior t ht i).2))
    (fun t ht => HasDerivAt.fun_sum
      (fun i _ => dH_deriv (dz t i) (interior t ht i).1 (interior t ht i).2))
    (fun t ht => simplex_hessian (z t) v (fun i => (interior t ht i).1)
      (fun i => (interior t ht i).2) (hz t) hv)
  have h0 (i) : z 0 i = x i := by simp [z]
  have h1 (i) : z 1 i = y i := by dsimp [z, v]; ring
  have hs (i) : slope (x i) = dH (x i) := by
    unfold slope dH
    rw [log_mul (xp i).ne' (sub_pos.mpr (xl i)).ne']
    ring
  simp only [h0, h1] at h
  simp only [remainder, hs, sum_sub_distrib, sum_add_distrib]
  dsimp [v] at h
  linarith only [h]

/-- The unused coordinate has twice the entropy contribution of a single
endpoint of an edge. The extra binary entropy has nonnegative tangent loss. -/
theorem unused_extra {x y : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) :
    remainder x y ≤ 2 * D x y := by
  rw [edge_remainder hx hx' hy hy']
  linarith only [D_nonneg hx hy, D_nonneg (sub_pos.mpr hx') (sub_pos.mpr hy')]

end SpectralEdge.Variation
end
