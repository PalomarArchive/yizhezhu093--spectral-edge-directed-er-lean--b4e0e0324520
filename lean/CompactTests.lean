module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Tactic.Linarith

/-! ## Diagonal extraction for integrals on compact second-countable spaces -/

@[expose] public section

noncomputable section
namespace SpectralEdge.CompactDisk
open MeasureTheory Filter Topology TopologicalSpace
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

omit [SecondCountableTopology K] [T2Space K] [BorelSpace K] in
lemma integral_bound (μ : Measure K) [IsProbabilityMeasure μ] (f : C(K,ℝ)) :
    ‖∫ x, f x ∂μ‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall (fun x => f.norm_coe_le_norm x))

omit [SecondCountableTopology K] [T2Space K] in
lemma integral_dist (μ : Measure K) [IsProbabilityMeasure μ] (f g : C(K,ℝ)) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ dist f g := by
  have hi (u : C(K,ℝ)) : Integrable u μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hi f) (hi g)]
  exact integral_bound μ (f-g)

/-- Choose a single subsequence on the countable dense family, then
use the uniform norm estimate to extend convergence to all tests. -/
theorem tests (P : ℕ → Measure K) [∀ n, IsProbabilityMeasure (P n)] :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ f : C(K,ℝ), ∃ x : ℝ,
      Tendsto (fun n => ∫ z, f z ∂P (s n)) atTop (𝓝 x) := by
  let F := denseSeq C(K,ℝ)
  let I (n j : ℕ) := ∫ z, F j z ∂P n
  let box (j : ℕ) := Set.Icc (-‖F j‖) ‖F j‖
  have hb (n : ℕ) : I n ∈ Set.univ.pi box := by
    intro j _
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using integral_bound (P n) (F j))
  have hc : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨x,_,s,hs,hl⟩ := hc.tendsto_subseq hb
  refine ⟨s,hs,fun f => cauchySeq_tendsto_of_complete ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε he
  have he' : 0 < ε/3 := by linarith
  obtain ⟨j,hj⟩ := (denseRange_denseSeq C(K,ℝ)).exists_dist_lt f he'
  change dist f (F j) < ε/3 at hj
  have hh := (tendsto_pi_nhds.mp hl j).cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hh _ he'
  refine ⟨N,fun m hm n hn => ?_⟩
  have ht := hN m hm n hn
  change dist (I (s m) j) (I (s n) j) < ε/3 at ht
  apply (dist_triangle4 _ (I (s m) j) (I (s n) j) _).trans_lt
  have hm' : dist (∫ z, f z ∂P (s m)) (I (s m) j) < ε/3 :=
    (integral_dist (P (s m)) f (F j)).trans_lt hj
  have hn' : dist (I (s n) j) (∫ z, f z ∂P (s n)) < ε/3 := by
    rw [dist_comm]
    exact (integral_dist (P (s n)) f (F j)).trans_lt hj
  linarith only [hm', ht, hn']

end SpectralEdge.CompactDisk
end
