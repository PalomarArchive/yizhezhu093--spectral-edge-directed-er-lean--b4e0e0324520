module

public import SpreadPhases
public import HeavyWindow

@[expose] public section

noncomputable section
namespace SpectralEdge.Plant
open MeasureTheory Filter Topology Finset Real Bernoulli Heavy SingularUpdate ModelMoment
open Bottom (pause finish)
variable {n : ℕ} {d D B K κ γ ε δ a α β b : ℝ} {z : ℂ}

structure Room (n : ℕ) (κ D α β : ℝ) : Prop where
  np : 0 < n
  logn : 1 ≤ log n
  wait : 200 ≤ pause n
  tail : 8*pause n ≤ finish n
  spread : ((pause n/200 : ℕ):ℝ) ≤ κ*n
  top : D ≤ (n:ℝ)/2
  bot : 0 < intensity n
  sparse : intensity n ≤ (n:ℝ)/2
  width : ((⌊α*n⌋₊+1:ℕ):ℝ) ≤ β*n
  short : 8*(⌊α*n⌋₊+1) ≤ n

theorem eventually_room (hκ : 0 < κ) (D : ℝ) (ha : 0 < α) (hb : α < β)
    (hs : α < 1/8) : ∀ᶠ n in atTop, Room n κ D α β := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hl
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,hl.eventually (eventually_ge_atTop 1),
      Bottom.pause_infty.eventually (eventually_ge_atTop 200),Bottom.finish_room,
      ht.eventually_lt_const hκ,hr.eventually (eventually_ge_atTop (2*D)),
      hr.eventually (eventually_ge_atTop (1/(β-α))),hr.eventually
        (eventually_ge_atTop (1/(1/8-α)))] with n hn h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hp : 0 < (n:ℝ) := by positivity
  change 1 ≤ log n at h₁
  change log n ^ 2 * exp (-log n) < κ at h₄
  rw [Real.exp_neg,Real.exp_log hp,← div_eq_mul_inv,div_lt_iff₀ hp] at h₄
  have h₈ : (finish n:ℝ) ≤ log n ^ 2 := Nat.floor_le (by positivity)
  have h₉ : 0 < log n := zero_lt_one.trans_le h₁
  have hf : ((⌊α*n⌋₊+1:ℕ):ℝ) ≤ α*n+1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  refine ⟨hn,h₁,h₂,h₃.2,?_,by linarith,Real.sqrt_pos.mpr h₉,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (show pause n/200 ≤ finish n by omega)).trans (h₈.trans h₄.le)
  · unfold intensity
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.log_le_sub_one_of_pos hp,sq_nonneg ((n:ℝ)-2)]⟩
  · linarith only [hf,(div_le_iff₀ (sub_pos.mpr hb)).mp h₆]
  exact_mod_cast (show (8:ℝ) * ((⌊α*n⌋₊+1:ℕ):ℝ) ≤ n by
    linarith only [hf,(div_le_iff₀ (sub_pos.mpr hs)).mp h₇])

end SpectralEdge.Plant
end
