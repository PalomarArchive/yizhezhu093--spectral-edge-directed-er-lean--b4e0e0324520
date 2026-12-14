module

public import SampleFubini

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

variable {X : ∀ n : ℕ, Ω n → ℂ → ℝ} {g : ℂ → ℝ}

/-- Choose samples in any event that has nonvanishing probability along
a subsequence. The same samples work for almost every shift. -/
theorem select {A : ∀ n, Set (Ω n)}
    (hA : ¬ Tendsto (fun n => law d n (A n)) atTop (𝓝 0))
    (hm : ∀ n, Measurable (Function.uncurry (X n))) (hg : Measurable g)
    (ht : ∀ᵐ z : ℂ ∂volume, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => law d n {ω | ε < |X n ω z - g z|}) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (x : ∀ n, Ω (s n)), StrictMono s ∧ (∀ n, x n ∈ A (s n)) ∧
      ∀ᵐ z ∂volume, Tendsto (fun n => X (s n) (x n) z) atTop (𝓝 (g z)) := by
  obtain ⟨ρ,hρ,hv,hv'⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℂ)
  rw [ENNReal.tendsto_nhds_zero] at hA
  push_neg at hA
  obtain ⟨p,hp,hA⟩ := hA
  have hF : ∃ᶠ n in atTop, p < law d n (A n) := by
    simpa [Filter.Frequently] using hA
  have hchoose (j : ℕ) : ∃ n, j ≤ n ∧ ∃ ω ∈ A n, ρ (failure X g (scale j) n ω) <
      ENNReal.ofReal (scale j) := by
    have hj : 0 < scale j := by unfold scale; positivity
    have h₀ := average_failure hm hg (hv'.ae_le ht) hj
    have h₁ := h₀.eventually_lt_const
      (ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hj, hp⟩)
    obtain ⟨n,⟨hn,hb⟩,ha⟩ := (((eventually_ge_atTop j).and h₁).and_frequently hF).exists
    refine ⟨n,hn,?_⟩
    by_contra! h
    have hsub : A n ⊆ {ω | ENNReal.ofReal (scale j) ≤ ρ (failure X g (scale j) n ω)} :=
      fun ω hω => h ω hω
    have hh := mul_le_mul_of_nonneg_left (ha.le.trans (measure_mono hsub))
      (zero_le (a := ENNReal.ofReal (scale j)))
    exact (not_lt.mpr (hh.trans (mul_meas_ge_le_lintegral
      (measurable_of_countable _) _))) hb
  choose s hs hω using hchoose
  choose x hx he using hω
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  obtain ⟨t,ht',hst'⟩ := strictMono_subseq_of_tendsto_atTop hst
  have htm : TendstoInMeasure ρ (fun j => X (s j) (x j)) atTop g := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hh := tendsto_nhdsWithin_iff.mp scale_limit |>.1
    have hl := ENNReal.tendsto_ofReal hh
    rw [ENNReal.ofReal_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [hh.eventually_lt_const hε] with j hj
    refine (measure_mono ?_).trans (he j).le
    intro z hz
    rw [mem_setOf, Real.dist_eq] at hz
    exact hj.trans_le hz
  obtain ⟨u,hu,hu'⟩ := (htm.comp ht'.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨(s ∘ t) ∘ u, fun j => x (t (u j)), hst'.comp hu, fun j => hx _, hv.ae_le hu'⟩

end SpectralEdge.ESD
end
