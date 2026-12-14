module

public import LogKernel
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! ## Avoiding every small Boolean matrix spectrum

At level s put a disk of radius exp(−s−2k²) around each eigenvalue of
each Boolean k-by-k matrix. The full union has area O(exp(−2s)).
Applying Borel–Cantelli in s rather than k gives all sizes at once,
without an extra finite-exception argument.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Separation
open MeasureTheory Filter Topology Bernoulli Metric
open scoped ENNReal

def radius (s k : ℕ) := Real.exp (-(s:ℝ)-2*(k:ℝ)^2)

def disks (s k : ℕ) : Set ℂ :=
  ⋃ (ω : Ω k) (i : Fin k), ball (Eigenlists.spectrum (matrix ω) i) (radius s k)

private theorem area (w : ℂ) (s k : ℕ) :
    volume (ball w (radius s k)) =
      ENNReal.ofReal (radius s k ^ 2) * volume (ball (0:ℂ) 1) := by
  rw [radius, Measure.addHaar_ball_of_pos _ _ (Real.exp_pos _),
    Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]

private theorem entropy (s k : ℕ) :
    (2:ℝ)^(k*k) * (k * radius s k ^ 2) ≤ Real.exp (-2)^s * Real.exp (-1)^k := by
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hk : (k:ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
  apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) ht (k*k))
    (mul_le_mul_of_nonneg_right hk (sq_nonneg (radius s k))) (by positivity)
      (by positivity)).trans
  unfold radius
  simp_rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hx : (k:ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (show k ≤ k^2 by nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le k)])
  nlinarith

private theorem disks_bound (s k : ℕ) :
    volume (disks s k) ≤ (ENNReal.ofReal (Real.exp (-2)))^s *
      ((ENNReal.ofReal (Real.exp (-1)))^k * volume (ball (0:ℂ) 1)) := by
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum fun _ => measure_iUnion_le _).trans
  simp_rw [area,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have hc : Fintype.card (Ω k) = 2^(k*k) := by simp [Ω,Fintype.card_fun]
  rw [hc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le)
  have h := ENNReal.ofReal_le_ofReal (entropy s k)
  simpa only [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^(k*k)),
    ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ Real.exp (-2)^s by positivity),
    ENNReal.ofReal_pow (Real.exp_pos (-2)).le, ENNReal.ofReal_pow (Real.exp_pos (-1)).le,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using h

theorem avoids :
    ∀ᵐ z : ℂ ∂volume, ∃ s : ℕ, ∀ k : ℕ, ∀ ω : Ω k, ∀ i : Fin k,
      radius s k ≤ ‖z - Eigenlists.spectrum (matrix ω) i‖ := by
  have hb : ∑' s, volume (⋃ k, disks s k) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun s =>
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (disks_bound s)))
    have ht : ENNReal.ofReal (Real.exp (-2)) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]; norm_num
    have hk : ENNReal.ofReal (Real.exp (-1)) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]; norm_num
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ht).ne')
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hk).ne')
        measure_ball_lt_top.ne)
  filter_upwards [ae_eventually_notMem hb] with z hz
  obtain ⟨s,hs⟩ := hz.exists
  refine ⟨s, fun k ω i => le_of_not_gt fun h => hs ?_⟩
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨ω, Set.mem_iUnion.mpr
    ⟨i,Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩⟩⟩

end SpectralEdge.Separation
end
