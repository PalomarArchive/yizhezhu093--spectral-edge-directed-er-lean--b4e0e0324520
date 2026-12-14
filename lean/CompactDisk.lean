module

public import CompactTests
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Complex.Basic

/-! ## Sequential compactness on a fixed closed disk

The subsequence from the continuous tests represents a probability
measure by Riesz–Markov–Kakutani. The proof on a general compact
second-countable Hausdorff space is also useful for extended messages.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.CompactDisk
open MeasureTheory Filter Topology TopologicalSpace CompactlySupported

theorem compact {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (P : ℕ → Measure K) [∀ n, IsProbabilityMeasure (P n)] :
    ∃ (μ : Measure K) (_ : IsProbabilityMeasure μ) (s : ℕ → ℕ), StrictMono s ∧
      ∀ f : K → ℝ, Continuous f →
        Tendsto (fun n => ∫ z, f z ∂P (s n)) atTop (𝓝 (∫ z, f z ∂μ)) := by
  obtain ⟨s,hs,h⟩ := tests P
  choose L hL using h
  have hi (n : ℕ) (u : C_c(K,ℝ)) : Integrable u (P (s n)) :=
    u.toContinuousMap.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  have lim (u : C_c(K,ℝ)) :
      Tendsto (fun n => ∫ z, u z ∂P (s n)) atTop (𝓝 (L u.toContinuousMap)) :=
    hL u.toContinuousMap
  let Λ : C_c(K,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun u => L u.toContinuousMap
      map_add' := by
        intro u v
        apply tendsto_nhds_unique (lim (u+v))
        exact ((lim u).add (lim v)).congr' (Eventually.of_forall fun n =>
          (integral_add (hi n u) (hi n v)).symm)
      map_smul' := by
        intro c u
        apply tendsto_nhds_unique (lim (c • u))
        exact ((lim u).const_mul c).congr' (Eventually.of_forall fun n =>
          (integral_const_mul c (μ := P (s n)) u).symm)
      monotone' := by
        intro u v huv
        have hpos : 0 ≤ L (v - u).toContinuousMap :=
          ge_of_tendsto (lim (v - u)) (Eventually.of_forall fun _ => integral_nonneg (sub_nonneg.mpr huv))
        have hsub : L (v - u).toContinuousMap = L v.toContinuousMap - L u.toContinuousMap := by
          apply tendsto_nhds_unique (lim (v - u))
          exact ((lim v).sub (lim u)).congr' (Eventually.of_forall fun n =>
            (integral_sub (hi n v) (hi n u)).symm)
        linarith }
  let e : C_c(K,ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have he : Λ e = 1 := by
    apply tendsto_nhds_unique (lim e)
    change Tendsto (fun n => ∫ _ : K, (1:ℝ) ∂P (s n)) atTop (𝓝 1)
    simp
  have hp : IsProbabilityMeasure (RealRMK.rieszMeasure Λ) := by
    constructor
    have h₁ := RealRMK.le_rieszMeasure_tsupport_subset Λ
      (f := e) (fun _ => ⟨zero_le_one, le_rfl⟩) (Set.subset_univ _)
    have h₂ := RealRMK.rieszMeasure_le_of_eq_one Λ
      (f := e) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
    simpa [he] using le_antisymm h₂ h₁
  refine ⟨_,hp,s,hs,fun f hf => ?_⟩
  let u : C_c(K,ℝ) := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
  change Tendsto (fun n => ∫ z, u z ∂P (s n)) atTop (𝓝 (∫ z, u z ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure Λ u]
  exact lim u

theorem extract {R : ℝ} (P : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (P n)]
    (hP : ∀ n, ∀ᵐ z ∂P n, ‖z‖ ≤ R) :
    ∃ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (s : ℕ → ℕ), StrictMono s ∧
      (∀ᵐ z ∂μ, ‖z‖ ≤ R) ∧ ∀ f : ℂ → ℝ, Continuous f →
      Tendsto (fun n => ∫ z, f z ∂P (s n)) atTop (𝓝 (∫ z, f z ∂μ)) := by
  classical
  let D := Metric.closedBall (0:ℂ) R
  have hD : IsCompact D := isCompact_closedBall _ _
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  obtain ⟨x,hx⟩ := (hP 0).exists
  have h0 : x ∈ D := by simpa [D, Metric.mem_closedBall] using hx
  let proj (z : ℂ) : D := if h : z ∈ D then ⟨z,h⟩ else ⟨x,h0⟩
  have hproj : Measurable proj :=
    Measurable.dite (f := fun y : D => y) (g := fun _ => ⟨x,h0⟩)
      measurable_id measurable_const hm
  let Q (n : ℕ) := (P n).map proj
  have : ∀ n, IsProbabilityMeasure (Q n) :=
    fun _ => (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  obtain ⟨ν,hν,s,hs,ht⟩ := compact Q
  have hv : Measurable (Subtype.val : D → ℂ) := measurable_subtype_coe
  refine ⟨ν.map Subtype.val, (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr hν, s, hs, ?_, ?_⟩
  · refine (ae_map_iff hv.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr ?_
    exact Eventually.of_forall fun y => by simpa only [D, Metric.mem_closedBall, dist_zero_right] using y.property
  intro f hf
  rw [integral_map hv.aemeasurable hf.aestronglyMeasurable]
  have hc : Continuous (fun y : D => f y) := hf.comp continuous_subtype_val
  apply (ht _ hc).congr'
  filter_upwards with n
  unfold Q
  rw [integral_map hproj.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hP (s n)] with z hz
  have hz' : z ∈ D := by simpa [D,Metric.mem_closedBall] using hz
  simp [proj, hz']

end SpectralEdge.CompactDisk
end
