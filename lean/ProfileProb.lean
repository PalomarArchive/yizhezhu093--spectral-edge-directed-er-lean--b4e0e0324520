module

public import ApproxProb

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

def errorVar (z : ℂ) : RV := fun _ ω => average (kernel z) ω

def pot (z : ℂ) (η : ℝ) : RV := fun _ ω => val η z ω

theorem regularization (hdet : ∀ n (ω : Ω n), (shifted z ω).det ≠ 0)
    (hs : SmallLog d z) : Approx d (errorVar z) (pot z) := by
  intro ε hε p hp
  have hδ : 0 < ε/2 := half_pos hε
  obtain ⟨S,hS,hS'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hs _ hδ).eventually_lt_const hp)).exists
  have hx : 0 < min (1/2) (ε/2 * Real.exp (-S)) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
    with η he he'
  change 0 < η at he
  have hη := (show η < min (1/2) (ε/2 * Real.exp (-S)) from he').le
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_lt_of_limsup_lt hS'] with n hn hp'
  refine lt_of_le_of_lt (measure_mono ?_) hp'
  intro ω hbad
  by_contra h
  have h₁ := (sandwich ω (hdet n ω) η 1).1
  have h₂ := good_unfloored hn ω (hdet n ω) hδ hS he hη (not_lt.mp h)
  change ε < |average (kernel z) ω - val η z ω| at hbad
  exact (not_lt.mpr (abs_le.mpr (by constructor <;> linarith))) hbad

def Concentrated (d : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ z : ℂ, Tendsto
    (fun n => ∫ ω, |val η z ω - mean d η z n| ∂law d n) atTop (𝓝 0)

theorem around_mean (hdet : ∀ n (ω : Ω n), (shifted z ω).det ≠ 0)
    (hs : SmallLog d z) (hc : Concentrated d) :
    Approx d (errorVar z) (fun η n _ => mean d η z n) := by
  apply (regularization hdet hs).trans
  intro η he ε hε p hp
  have ht := ENNReal.tendsto_ofReal ((hc η he z).div_const ε)
  rw [zero_div, ENNReal.ofReal_zero] at ht
  filter_upwards [ht.eventually_lt_const hp] with n hn
  let f := fun ω : Ω n => |val η z ω - mean d η z n|
  have h₁ := mul_meas_ge_le_integral_of_nonneg (μ := law d n) (f := f)
    (Eventually.of_forall fun _ => abs_nonneg _) Integrable.of_finite ε
  have h₂ : (law d n).real {ω | ε ≤ f ω} ≤ (∫ ω, f ω ∂law d n) / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact h₁
  have h₃ := ENNReal.ofReal_le_ofReal h₂
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h₃
  refine lt_of_le_of_lt (measure_mono ?_) (h₃.trans_lt hn)
  intro ω h
  exact (show ε < f ω from h).le

def target (d η : ℝ) (z : ℂ) := primitive 0 (MeanGreen.slope d η) ‖z‖

theorem target_limit (hd : 1 < d) (he : 0 < η) (z : ℂ) :
    Tendsto (fun n => mean d η z n - mean d η 0 n) atTop (𝓝 (target d η z)) := by
  obtain ⟨u,hu,h⟩ := Radial.direction z
  have hi := MeanGreen.increment (Neighborhood.trace_limit hd) he hu ‖z‖
  simpa only [target, mean, val_eq, prof, ← h, Complex.ofReal_zero, zero_mul] using hi

def profile (d : ℝ) (w z : ℂ) :=
  limsup (fun j => target d (scale j) z - target d (scale j) w) atTop

theorem profile_meas (hd : 1 < d) (w : ℂ) : Measurable (profile d w) := by
  apply Measurable.limsup
  intro j
  have hs : 0 < scale j := by unfold scale; positivity
  have h : Continuous (primitive 0 (MeanGreen.slope d (scale j))) :=
    continuous_iff_continuousAt.mpr fun x =>
      (primitive_deriv 0 (lip d hs (norm_one (α := ℂ)))
        (Neighborhood.trace_limit hd _ hs 1 norm_one) x).continuousAt
  exact (h.comp continuous_norm).measurable.sub measurable_const

theorem compare (hd : 1 < d) (hc : Concentrated d) (hs : ∀ᵐ z ∂volume, SmallLog d z) :
    ∃ w : ℂ, ∀ᵐ z : ℂ ∂volume, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => law d n {ω | ε <
        |average (kernel z) ω - average (kernel w) ω - profile d w z|}) atTop (𝓝 0) := by
  obtain ⟨w,hw,hw'⟩ := (hs.and regular_ae).exists
  refine ⟨w,?_⟩
  filter_upwards [hs,regular_ae] with z hz hz'
  have hh := (around_mean hz' hz hc).sub (around_mean hw' hw hc)
  suffices h : Approx d (fun n ω => errorVar z n ω - errorVar w n ω)
      (fun η _ _ => target d η z - target d η w) from fun _ hδ => h.limit hδ
  apply hh.trans
  intro η he ε hε p hp
  have h := (target_limit hd he z).sub (target_limit hd he w)
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  rw [Real.dist_eq, sub_sub_sub_cancel_right] at hn
  have h₁ : {_ω : Ω n | ε < |mean d η z n - mean d η w n -
        (target d η z - target d η w)|} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ => not_lt.mpr hn.le)
  rw [h₁, measure_empty]
  exact hp

end SpectralEdge.ESD
end
