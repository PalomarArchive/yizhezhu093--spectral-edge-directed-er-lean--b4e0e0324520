import FiniteObserve

/-! ## A dual estimate for one list of children

In a Green column, multiply depth j by 1−jt, with t the reciprocal of
the boundary depth. In a row touching only one child list this produces
the error t times the parent entry minus t times the child sum. The
inductive estimate below charges each column entry only at adjacent
levels, independently of the height of the tree.
-/
noncomputable section
namespace SpectralEdge.TreeGreen
open Finset
variable {η t B : ℝ}

def charge (η t : ℝ) := 2*t^2/η

lemma charge_nonneg (he : 0 < η) (t : ℝ) : 0 ≤ charge η t := by
  unfold charge
  positivity

/-- The branch error is measured in dual form, avoiding division by
a small diagonal message. The extra term on the left pays the cost
that its parent incurs when cutting off this branch. -/
def Pays (η t B : ℝ) (p g R : ℂ) (X C : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a →
    2*a*‖R‖ + charge η t * B * ‖g‖^2 ≤ X * a^2 + charge η t * ‖p‖^2 + C

def Test (F : ℂ) (U C : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → 2*a*‖F‖ ≤ U*a^2 + C

lemma young (he : 0 < η) (ht : 0 ≤ t) (a : ℝ) (x : ℂ) :
    2*a*‖(t:ℂ)*x‖ ≤ η/2*a^2 + charge η t * ‖x‖^2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, charge]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (η*a-2*t*‖x‖)]

/-- The isolated boundary coordinate has diagonal message 1/η. -/
lemma leaf (he : 0 < η) (ht : 0 ≤ t) (hb : 0 ≤ B) (p g y : ℂ) :
    Pays η t B p g (Complex.I * ((1/η : ℝ):ℂ) * ((t:ℂ)*p))
      (1/η) (2*charge η t*B*(‖g‖^2+‖y‖^2)) := by
  intro a _
  have hh := young he ht (a*(1/η)) p
  have ht' : η/2 * (a*(1/η))^2 ≤ 1/η*a^2 := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) he]
    nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg η)]
  rw [norm_mul, norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1:ℝ)/η)]
  have hc := charge_nonneg he t
  linarith only [hh, ht', mul_nonneg (mul_nonneg hc hb) (sq_nonneg ‖g‖),
    mul_nonneg (mul_nonneg hc hb) (sq_nonneg ‖y‖)]

variable {ι : Type*}

/-- Eliminate a child list, including the error resulting from the cutoff. -/
theorem collect (he : 0 < η) (ht : 0 ≤ t) (s : Finset ι) (hB : (s.card : ℝ) ≤ B)
    (p g : ℂ) (v R : ι → ℂ) (X C : ι → ℝ)
    (h : ∀ i ∈ s, Pays η t B g (v i) (R i) (X i) (C i)) :
    Test ((t:ℂ)*p - (t:ℂ)*(∑ i ∈ s, v i) - ∑ i ∈ s, R i)
      (η + ∑ i ∈ s, X i)
      (charge η t * ‖p‖^2 + charge η t * B * ‖g‖^2 + ∑ i ∈ s, C i) := by
  intro a ha
  have hc := charge_nonneg he t
  have hv : ‖∑ i ∈ s, v i‖^2 ≤ B * ∑ i ∈ s, ‖v i‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    have hh := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖v i‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hB (sum_nonneg fun _ _ => sq_nonneg _))
  have hs := sum_le_sum (s := s) fun i hi => h i hi a ha
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul] at hs
  have hnorm := (norm_sub_le ((t:ℂ)*p - (t:ℂ)*(∑ i ∈ s, v i)) (∑ i ∈ s, R i)).trans
    (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
  apply (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2*a)).trans
  linarith only [young he ht a p, young he ht a (∑ i ∈ s, v i), hs,
    mul_le_mul_of_nonneg_left hv hc,
    mul_le_mul_of_nonneg_right hB (mul_nonneg hc (sq_nonneg ‖g‖))]

end SpectralEdge.TreeGreen
end
