module

public import BottomCost

/-!
## Explicit scales in the two-epoch walk

The last (log n)^(7/4) steps of the first epoch are allowed to be
arbitrary unit increments. The final epoch has ⌊(log n)²⌋ steps. These
steps may each cost a constant times √n in negative log-product.
-/

@[expose] public section

namespace SpectralEdge.Bottom
open MeasureTheory Filter Topology
noncomputable section

def pause (n : ℕ) := ⌈(Real.log n)^(7/4:ℝ)⌉₊
def finish (n : ℕ) := ⌊(Real.log n)^2⌋₊
def driftBase (C : ℝ) (n : ℕ) := ((Real.log n)^(1/4:ℝ) / C)^(1/8:ℝ)

private theorem log_infty : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem pause_infty : Tendsto pause atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/4)).comp log_infty)

theorem finish_room : ∀ᶠ n in atTop, 4 ≤ pause n ∧ 8*pause n ≤ finish n := by
  have h1 : Tendsto (fun n : ℕ => (Real.log n)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp log_infty
  have h7 : Tendsto (fun n : ℕ => (Real.log n)^(7/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/4)).comp log_infty
  filter_upwards [pause_infty.eventually (eventually_ge_atTop 4),
    log_infty.eventually (eventually_gt_atTop 0), h1.eventually (eventually_ge_atTop 16),
    h7.eventually (eventually_ge_atTop 1)] with n h4 hp hh hy
  refine ⟨h4,Nat.le_floor ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have he : (Real.log n)^(7/4:ℝ) * (Real.log n)^(1/4:ℝ) = (Real.log n)^2 := by
    rw [← Real.rpow_add hp,show (7/4:ℝ)+1/4 = (2:ℕ) by norm_num,Real.rpow_natCast]
  have hz := Nat.ceil_lt_add_one (show 0 ≤ (Real.log n)^(7/4:ℝ) by positivity)
  unfold pause
  nlinarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hy)]

theorem drift_infty {C : ℝ} (hC : 0 < C) : Tendsto (driftBase C) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    ((((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp log_infty)).atTop_div_const hC)

theorem drift_probability {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, 2 ≤ driftBase C n ∧
      driftBase C n ^ 8 * (C * (Real.log n)^(-(1/4):ℝ)) = 1 := by
  filter_upwards [(drift_infty hC).eventually (eventually_ge_atTop 2),
    log_infty.eventually (eventually_gt_atTop 0)] with n hn hp
  refine ⟨hn,?_⟩
  have hx : 0 < (Real.log n)^(1/4:ℝ) := Real.rpow_pos_of_pos hp _
  rw [driftBase,← Real.rpow_mul_natCast (div_pos hx hC).le,
    show (1/8:ℝ)*(8:ℕ)=1 by norm_num, Real.rpow_one, Real.rpow_neg hp.le]
  field_simp

theorem finish_negligible (B : ℝ) :
    Tendsto (fun n : ℕ => finish n * B * Real.sqrt n / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.log n)^2 / Real.sqrt n) atTop (𝓝 0) := by
    have hv := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,Real.sqrt_eq_rpow,Real.rpow_two] using
      hv.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf : Tendsto (fun n : ℕ => (finish n:ℝ) / Real.sqrt n) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => by positivity)
      (fun n => div_le_div_of_nonneg_right (Nat.floor_le (sq_nonneg _)) (Real.sqrt_nonneg _))
  have ht := hf.mul_const B
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < Real.sqrt n := by positivity
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  field_simp
  rw [he]
  ring

/-- A ready-to-use cost bound at the logarithmic endpoint. -/
theorem total_cost {A K B ε : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (he : 0 < ε)
    (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (N:ℝ) ≤ ε^2*n →
      ∀ X : ℕ → ℕ, ∀ Y : ℕ → ℝ,
        Y 0 ≤ ε*n →
        (∀ t < N, Y (t+1) ≤ Y t ∨
          ((N-t)/16 < X t ∧ Y (t+1) ≤ Y t + A + K * Real.sqrt ((n:ℝ)/X t))) →
        (∀ t < finish n, Y (N+t+1) ≤ Y (N+t) + B * Real.sqrt n) →
        Y (N+finish n) ≤ (2 + A + 8*K)*ε*n := by
  filter_upwards [(finish_negligible B).eventually_lt_const he,
    eventually_gt_atTop (0:ℕ)] with n hn hp
  intro N hN X Y h0 h1 h2
  have hf := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn
  have ha : A*N ≤ A*(ε*n) := by
    apply mul_le_mul_of_nonneg_left _ hA
    exact hN.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n))
  have hk := mul_le_mul_of_nonneg_left (scale_cost he.le hN)
    (show 0 ≤ 8*K by positivity)
  apply (full_cost n N (finish n) hA hK X Y h1 h2).trans
  linarith only [h0,hf,ha,hk]

end
end SpectralEdge.Bottom
