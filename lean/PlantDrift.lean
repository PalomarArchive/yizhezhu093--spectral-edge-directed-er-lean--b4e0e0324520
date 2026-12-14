module

public import PlantProcess

/-! # Numerical choices for the drift estimates -/

@[expose] public section

namespace SpectralEdge.Plant.Plan
open Filter Topology
noncomputable section

variable {κ D : ℝ}

def intensity (κ : ℝ) := ((2:ℝ)^8 * 8000)^2 / κ

theorem intensity_ok (hκ : 0 < κ) (hd : intensity κ ≤ D) :
    (2:ℝ)^8 * (8000 / Real.sqrt (κ*D)) ≤ 1 := by
  have h := (div_le_iff₀' hκ).mp hd
  have hl : (2:ℝ)^8 * 8000 ≤ Real.sqrt (κ*D) := Real.le_sqrt_of_sq_le h
  rw [← mul_div_assoc]
  exact (div_le_one (lt_of_lt_of_le (by norm_num) hl)).mpr hl

def drift (κ : ℝ) := Bottom.driftBase (8000 / Real.sqrt κ)

theorem drift_infty (hκ : 0 < κ) : Tendsto (drift κ) atTop atTop :=
  Bottom.drift_infty (by positivity)

theorem drift_cost (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ drift κ n ∧
      drift κ n ^ 8 * (8000 / Real.sqrt (κ * Real.sqrt (Real.log n))) ≤ 1 := by
  filter_upwards [Bottom.drift_probability (show 0 < 8000/Real.sqrt κ by positivity),
    eventually_ge_atTop (1:ℕ)] with n hn hp
  refine ⟨hn.1,?_⟩
  have he := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hp)
  rw [Real.sqrt_mul hκ.le,div_mul_eq_div_div,div_eq_mul_inv (8000 / Real.sqrt κ),
    Real.sqrt_eq_rpow (Real.sqrt (Real.log n)), Real.sqrt_eq_rpow (Real.log n),← Real.rpow_mul he,
    show (1/2:ℝ)*(1/2)=1/4 by norm_num,← Real.rpow_neg he]
  exact hn.2.le

theorem error_small (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => 1 / (2:ℝ)^(3*Bottom.pause n) + 2 / (drift κ n)^4)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / (2:ℝ)^(3*Bottom.pause n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num :
      (1:ℝ) < 2)).comp (tendsto_atTop_mono (f := Bottom.pause) (fun _ => by omega)
        Bottom.pause_infty))
  have h2 : Tendsto (fun n : ℕ => 2 / (drift κ n)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp (drift_infty hκ))
  simpa only [zero_add] using h1.add h2

end
end SpectralEdge.Plant.Plan
