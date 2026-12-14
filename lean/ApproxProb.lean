module

public import EnvelopeLimit

@[expose] public section

noncomputable section
namespace SpectralEdge.ESD
open MeasureTheory Filter Topology Set Bernoulli ModelMoment ModelEdge
open LogKernel Envelope MeanGreen ProfileLimit
open scoped ENNReal
variable {n : ℕ} {d η R δ : ℝ} {z w : ℂ} {μ : Measure ℂ}

abbrev RV := ∀ n : ℕ, Ω n → ℝ

/-- An approximation in probability, with the two limits taken in order. -/
def Approx (d : ℝ) (X : RV) (Y : ℝ → RV) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ p : ℝ≥0∞, 0 < p →
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, law d n {ω | ε < |X n ω - Y η n ω|} < p

theorem Approx.sub {X X' : RV} {Y Y' : ℝ → RV}
    (h : Approx d X Y) (h' : Approx d X' Y') :
    Approx d (fun n ω => X n ω - X' n ω) (fun η n ω => Y η n ω - Y' η n ω) := by
  intro ε hε p hp
  have hh := ENNReal.half_pos hp.ne'
  filter_upwards [h _ (half_pos hε) _ hh, h' _ (half_pos hε) _ hh] with η hη hη'
  filter_upwards [hη,hη'] with n hn hn'
  refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add hn hn').trans_eq (ENNReal.add_halves p)))
  intro ω hω
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := not_or.mp hbad
  have h₃ : |X n ω - Y η n ω| ≤ ε / 2 := not_lt.mp h₁
  have h₄ : |X' n ω - Y' η n ω| ≤ ε / 2 := not_lt.mp h₂
  change ε < |X n ω - X' n ω - (Y η n ω - Y' η n ω)| at hω
  apply (not_lt.mpr _ hω)
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h₃,abs_le.mp h₄]))

theorem Approx.trans {X : RV} {Y Z : ℝ → RV}
    (h : Approx d X Y)
    (h' : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∀ p : ℝ≥0∞, 0 < p →
      ∀ᶠ n in atTop, law d n {ω | ε < |Y η n ω - Z η n ω|} < p) :
    Approx d X Z := by
  intro ε hε p hp
  have hh := ENNReal.half_pos hp.ne'
  filter_upwards [h _ (half_pos hε) _ hh, self_mem_nhdsWithin] with η hη he
  filter_upwards [hη,h' η he _ (half_pos hε) _ hh] with n hn hn'
  refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add hn hn').trans_eq (ENNReal.add_halves p)))
  intro ω hω
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := not_or.mp hbad
  have h₃ : |X n ω - Y η n ω| ≤ ε/2 := not_lt.mp h₁
  have h₄ : |Y η n ω - Z η n ω| ≤ ε/2 := not_lt.mp h₂
  exact (not_lt.mpr ((abs_sub_le _ _ _).trans
    ((add_le_add h₃ h₄).trans_eq (add_halves _)))) hω

def scale (j : ℕ) := 1 / ((j:ℝ)+1)

theorem scale_limit : Tendsto scale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun j => show 0 < 1 / ((j:ℝ)+1) by positivity)⟩

theorem Approx.cauchy {X : RV} {f : ℝ → ℝ}
    (h : Approx d X (fun η _ _ => f η)) : CauchySeq (fun j => f (scale j)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hh := scale_limit.eventually (h (ε/3) (by positivity) _ (ENNReal.half_pos one_ne_zero))
  obtain ⟨j,hj⟩ := eventually_atTop.1 hh
  refine ⟨j,fun k hk l hl => ?_⟩
  obtain ⟨n,hn,hn'⟩ := ((hj k hk).and (hj l hl)).exists
  have hu := (measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add hn hn').trans_eq (ENNReal.add_halves _))
  have hex : ∃ ω : Ω n, |X n ω - f (scale k)| ≤ ε/3 ∧ |X n ω - f (scale l)| ≤ ε/3 := by
    by_contra! hne
    have hsub : (univ : Set (Ω n)) ⊆ {ω | ε/3 < |X n ω - f (scale k)|} ∪
        {ω | ε/3 < |X n ω - f (scale l)|} := by
      intro ω _
      exact or_iff_not_imp_left.mpr fun hbad => hne ω (not_lt.mp hbad)
    exact (lt_irrefl (1:ℝ≥0∞)) ((measure_univ (μ := law d n)).symm.trans_lt
      ((measure_mono hsub).trans_lt hu))
  obtain ⟨ω,h₁,h₂⟩ := hex
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

theorem Approx.limit {X : RV} {f : ℝ → ℝ}
    (h : Approx d X (fun η _ _ => f η)) (hδ : 0 < δ) :
    Tendsto (fun n => law d n {ω |
      δ < |X n ω - limsup (fun j => f (scale j)) atTop|}) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete h.cauchy
  rw [ha.limsup_eq]
  refine ENNReal.tendsto_nhds_zero.mpr fun p hp => ?_
  obtain ⟨j,hj,hj'⟩ := ((scale_limit.eventually (h _ (half_pos hδ) p hp)).and
    (Metric.tendsto_nhds.mp ha _ (half_pos hδ))).exists
  rw [Real.dist_eq] at hj'
  filter_upwards [hj] with n hn
  refine (measure_mono ?_).trans hn.le
  intro ω hω
  exact lt_of_not_ge fun hbad => (not_lt.mpr ((abs_sub_le _ _ _).trans
    ((add_le_add hbad hj'.le).trans_eq (add_halves _)))) hω

end SpectralEdge.ESD
end
