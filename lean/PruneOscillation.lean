module

public import PruneMatch

/-! ## Uniform angular control over all induced subgraphs

The observable at vertex i is the supremum of the angular oscillation
of its paired resolvent entry over every induced subgraph containing i,
every positive radius, and both phases. Its mean over all vertices
tends to zero. Thus the choice of a subgraph need not be independent
of any entry in the original matrix. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Prune
open TreeSpace Neighborhood TreeGreen BlockGreen MeasureTheory Filter Topology LocalTests
open scoped ENNReal
variable {n m k : ℕ} {τ : Ω} {ℓ : Word → Fin n}
  {ω : Bernoulli.Ω n} {i : Fin n} {η d : ℝ}

def values (η : ℝ) (i : Fin n) (ω : Bernoulli.Ω n) : Set ℝ :=
  {a | a = 0 ∨ ∃ (m : ℕ) (e : Fin m ↪ Fin n) (j : Fin m) (r : ℝ) (w v : ℂ),
    e j = i ∧ 0 < r ∧ ‖w‖ = 1 ∧ ‖v‖ = 1 ∧
    a = |paired (Bernoulli.matrix (induced ω e)) w η r j -
      paired (Bernoulli.matrix (induced ω e)) v η r j|}

def osc (η : ℝ) (i : Fin n) (ω : Bernoulli.Ω n) := sSup (values η i ω)

theorem values_bound (he : 0 < η) (i : Fin n) (ω : Bernoulli.Ω n) :
    ∀ a ∈ values η i ω, a ≤ 1/η + 1/η := by
  rintro a (rfl | ⟨m,e,j,r,w,v,_,_,hw,hv,rfl⟩)
  · positivity
  · exact (abs_sub _ _).trans (add_le_add (paired_bound _ hw he r j) (paired_bound _ hv he r j))

theorem osc_nonneg (he : 0 < η) (i : Fin n) (ω : Bernoulli.Ω n) : 0 ≤ osc η i ω :=
  le_csSup (show BddAbove (values η i ω) from ⟨_,values_bound he i ω⟩) (Or.inl rfl)

theorem osc_bound (he : 0 < η) (i : Fin n) (ω : Bernoulli.Ω n) :
    |osc η i ω| ≤ 1/η + 1/η := by
  rw [abs_of_nonneg (osc_nonneg he i ω)]
  exact csSup_le ⟨0,Or.inl rfl⟩ (values_bound he i ω)

theorem osc_upper (he : 0 < η) (e : Fin m ↪ Fin n) (j : Fin m)
    {r : ℝ} (hr : 0 < r) {w v : ℂ} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    |paired (Bernoulli.matrix (induced ω e)) w η r j -
      paired (Bernoulli.matrix (induced ω e)) v η r j| ≤ osc η (e j) ω :=
  le_csSup (show BddAbove (values η (e j) ω) from ⟨_,values_bound he _ _⟩)
    (Or.inr ⟨m,e,j,r,w,v,rfl,hr,hw,hv,rfl⟩)

theorem osc_match (he : 0 < η) (h : Match k i ω τ ℓ) : osc η i ω ≤ 2*err η k τ := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro a (rfl | ⟨m,e,j,r,w,v,rfl,hr,hw,hv,rfl⟩)
  · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨_,hf⟩ := restrict (e := e) (i := j) h
  have h₁ := (match_bound hr he hw hf).trans (err_le he _ _ _ _)
  have h₂ := (match_bound hr he hv hf).trans (err_le he _ _ _ _)
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

def mean (η : ℝ) (ω : Bernoulli.Ω n) := (∑ i, osc η i ω) / n

theorem mean_nonneg (he : 0 < η) (ω : Bernoulli.Ω n) : 0 ≤ mean η ω :=
  div_nonneg (Finset.sum_nonneg fun i _ => osc_nonneg he i ω) (Nat.cast_nonneg _)

theorem mean_limit (hd : 1 < d) (he : 0 < η) :
    Tendsto (fun n => ∫ ω, mean η ω ∂Bernoulli.law d n) atTop (𝓝 0) := by
  let A := localTest d (cylinder_pos hd)
  have hu (m n) (i j : Fin n) : (A m n i).mass = (A m n j).mass := by
    funext τ
    simp only [Test.mass, Test.den, A, localTest, mass_eq]
  have hcap (m τ) : Tendsto (fun n => (A m (n+1) 0).mass τ) atTop (𝓝 1) := by
    have hp := cylinder_pos hd m τ
    have hh := event_limit (zero_lt_one.trans hd).le m τ (fun _ => 0)
    have h := hh.div (tendsto_const_nhds.max hh)
      (show max ((law d).real (cylinder m τ)) ((law d).real (cylinder m τ)) ≠ 0 by
        rw [max_self]; exact hp.ne')
    rw [max_self, div_self hp.ne'] at h
    exact h
  have hz : ∀ᵐ τ ∂law d, Tendsto (fun m => 2*err η m τ) atTop (𝓝 0) := by
    filter_upwards [err_limit hd he] with τ ht
    simpa only [mul_zero] using ht.const_mul 2
  have ht := transfer A hu hcap (X := fun _ => osc η) (Y := fun _ => 0)
    (by positivity : 0 ≤ 1/η + 1/η) (fun _ => osc_bound he)
    (fun _ => by rw [abs_zero]; positivity) (integrable_const 0)
    (fun m => measurable_const.mul (err_meas η m)) hz
  have hh : ∀ m n i τ ω, ω ∈ (A m n i).E τ → |osc η i ω - 0| ≤ 2*err η m τ := by
    intro m n i τ ω hω
    obtain ⟨ℓ,hm,_⟩ := (show ω ∈ finiteEvent m i τ from hω)
    rw [sub_zero,abs_of_nonneg (osc_nonneg he i ω)]
    exact osc_match he hm
  simpa only [mean,integral_zero] using ht hh

theorem mean_probability (hd : 1 < d) (he : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Bernoulli.law d n {ω | δ < mean η ω}) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal ((mean_limit hd he).div_const δ)
  rw [zero_div, ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := Bernoulli.law d n)
    (f := mean η) (Eventually.of_forall (mean_nonneg he)) Integrable.of_finite δ
  rw [mul_comm] at hm
  apply le_trans (measure_mono (show {ω : Bernoulli.Ω n | δ < mean η ω} ⊆ {ω | δ ≤ mean η ω} from
    fun ω h => (show δ < mean η ω from h).le))
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal ((le_div_iff₀ hδ).mpr hm)

end SpectralEdge.Prune
end
