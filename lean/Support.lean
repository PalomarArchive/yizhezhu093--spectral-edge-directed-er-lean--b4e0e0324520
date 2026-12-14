module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
## Section 6: no annular gaps and support in the plane

This part uses a genuine finite Borel measure on ℂ. Its support is defined by
positive mass of every open ball. The proof includes the origin and boundary.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Radial
open MeasureTheory Set Filter Topology Metric

def cdf (μ : Measure ℂ) (r : ℝ) : ℝ := μ.real (closedBall 0 r)

def supported (μ : Measure ℂ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < μ (ball z ε)

def rotational (μ : Measure ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ S : Set ℂ, IsOpen S →
    μ ((fun z : ℂ => u * z) ⁻¹' S) = μ S

variable {μ : Measure ℂ} {a b R : ℝ}

theorem regular_radius [IsFiniteMeasure μ] (hab : a < b) :
    ∃ r ∈ Ioo a b, ContinuousAt (cdf μ) r := by
  have hm : Monotone (cdf μ) := fun _ _ h =>
    measureReal_mono (closedBall_subset_closedBall h)
  by_contra! hn
  have hnull := hm.countable_not_continuousAt.measure_zero (volume : Measure ℝ)
  have hz : volume (Ioo a b) = 0 :=
    measure_mono_null (fun x hx => hn x hx) hnull
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

theorem compact_has_support {K : Set ℂ} (hc : IsCompact K) (hm : μ K ≠ 0) :
    ∃ w ∈ K, supported μ w := by
  by_contra h
  apply hm
  refine hc.induction_on (p := fun S => μ S = 0) (measure_empty)
    (fun _ _ hst ht => measure_mono_null hst ht)
    (fun _ _ hs ht => measure_union_null hs ht) ?_
  intro w hw
  have hn : ¬ supported μ w := fun hs => h ⟨w, hw, hs⟩
  unfold supported at hn
  push_neg at hn
  obtain ⟨ε, hp, hzero⟩ := hn
  exact ⟨ball w ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hp),
    le_antisymm hzero bot_le⟩

theorem annulus_point [IsFiniteMeasure μ] (hr : cdf μ a < cdf μ b) :
    ∃ w : ℂ, a ≤ ‖w‖ ∧ ‖w‖ ≤ b ∧ supported μ w := by
  let K := closedBall (0 : ℂ) b \ ball 0 a
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hp : μ K ≠ 0 := by
    intro h
    have hi : closedBall (0 : ℂ) b ⊆ closedBall 0 a ∪ K := by
      intro z hz
      by_cases hz' : z ∈ ball (0 : ℂ) a
      · exact Or.inl (ball_subset_closedBall hz')
      · exact Or.inr ⟨hz, hz'⟩
    have hu := (measureReal_mono (μ := μ) hi).trans (measureReal_union_le _ _)
    have h0 : μ.real K = 0 := by simp [measureReal_def, h]
    rw [h0, add_zero] at hu
    exact (not_le_of_gt hr) hu
  obtain ⟨w, ⟨hb, ha⟩, hw⟩ := compact_has_support hk hp
  simp only [mem_closedBall, mem_ball, dist_zero_right, not_lt] at ha hb
  exact ⟨w, ha, hb, hw⟩

theorem direction (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) * u := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]
  · have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem rotate_into_ball {w z : ℂ} {ε : ℝ} (hrot : rotational μ)
    (hw : supported μ w) (hd : |‖w‖ - ‖z‖| < ε) : 0 < μ (ball z ε) := by
  obtain ⟨u, hu, hzu⟩ := direction z
  obtain ⟨v, hv, hwv⟩ := direction w
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hm : (u/v) * w - z = ((‖w‖ - ‖z‖ : ℝ) : ℂ) * u := by
    rw [Complex.ofReal_sub, sub_mul, ← hzu]
    congr 1
    calc
      _ = u / v * ((‖w‖ : ℂ) * v) := congrArg (u / v * ·) hwv
      _ = _ := by field_simp
  have hx : w ∈ (fun y : ℂ => u/v * y) ⁻¹' ball z ε := by
    change dist (u/v * w) z < ε
    rwa [dist_eq_norm, hm, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have ho : IsOpen ((fun y : ℂ => u/v * y) ⁻¹' ball z ε) := isOpen_ball.preimage (show Continuous (fun y : ℂ => u/v * y) by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho w hx
  rw [← hrot (u / v) (by rw [norm_div, hu, hv, div_one]) _ isOpen_ball]
  exact lt_of_lt_of_le (hw δ hδ) (measure_mono hsub)

/-- Strict increase need only be shown at continuity points in the open disk. -/
theorem disk_in_support [IsFiniteMeasure μ] (hR : 0 < R) (hrot : rotational μ)
    (hinc : ∀ a b : ℝ, 0 < a → a < b → b < R →
      ContinuousAt (cdf μ) a → ContinuousAt (cdf μ) b → cdf μ a < cdf μ b)
    (z : ℂ) (hz : ‖z‖ ≤ R) : supported μ z := by
  intro ε he
  have h : max 0 (‖z‖ - ε) < min R (‖z‖ + ε) := by
    have hn := norm_nonneg z
    exact max_lt (lt_min hR (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨a, ⟨ha, ha'⟩, ca⟩ := regular_radius (μ := μ) h
  obtain ⟨b, ⟨hab, hb⟩, cb⟩ := regular_radius (μ := μ) ha'
  obtain ⟨ha0, haε⟩ := max_lt_iff.mp ha
  obtain ⟨hbR, hbε⟩ := lt_min_iff.mp hb
  obtain ⟨w, hw₁, hw₂, hs⟩ := annulus_point (hinc a b ha0 hab hbR ca cb)
  exact rotate_into_ball hrot hs (abs_lt.mpr ⟨by linarith, by linarith⟩)

end SpectralEdge.Radial
end
