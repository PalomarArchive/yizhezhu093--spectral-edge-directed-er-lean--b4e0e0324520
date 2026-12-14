module

public import Change
public import JointProjection

@[expose] public section

noncomputable section
namespace SpectralEdge.Joint.Data
open MeasureTheory ProbabilityTheory Star JointCampbell Transport Real
variable {d η t : ℝ} {R : Vec} (A : Data d η R)
theorem mx : Measurable A.X := (msgs_meas R).comp (A.mu.prodMk A.mv)

theorem logU (i : Bool) (he : 0 < η) (hr : 0 < coord i R) :
    Integrable (fun ω => log (coord i (A.U ω))) A.P :=
  log_int ((coord_meas i).comp A.mu) (fun ω => he.trans_le (A.lowerU i ω))
    (A.intU i he hr) (integrable_const (η⁻¹))
    (fun ω => one_div_le_one_div_of_le he (A.lowerU i ω) |>.trans_eq (one_div η) |>
      fun h => (one_div (coord i (A.U ω))).symm.le.trans h)

theorem logX (i : Bool) (he : 0 < η) (hr : 0 < coord i R) :
    Integrable (fun ω => log (coord i (A.X ω))) A.P := by
  simp only [X, coord_msg]
  exact msg_log_int he hr (A.lowerU i) (A.lower i) ((coord_meas i).comp A.mu)
    ((coord_meas i).comp A.mv) (A.intU i he hr)

def pairFlux (i j : Bool) (t : ℝ) (ω : A.Ω) :=
  flow (coord i (A.V ω)) (coord i (A.U ω)) (pairChange i j t R (A.V ω) (A.U ω))
def ordinaryFlux (i j : Bool) (t : ℝ) (ω : A.Ω) :=
  ∑ k ∈ Finset.range (A.N ω), integrand i j t R (A.U ω - A.Y k ω) (A.V ω) (A.Y k ω)

theorem pair_zero (i j : Bool) (he : 0 < η) (hr : 0 < coord i R) (hu : 0 < coord j R)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Integrable (A.pairFlux i j t) A.P ∧ (∫ ω, A.pairFlux i j t ω ∂A.P) = 0 := by
  have hU := A.logU i he hr
  have hV : Integrable (fun ω => log (coord i (A.V ω))) A.P :=
    (A.same.comp (coord_meas i).log).integrable_snd hU
  refine symmetric_zero A.mv A.mu (coord_meas i) (iid_swap A.mv A.mu A.independent.symm A.same.symm)
    hV hU (pc_meas i j t R) (pairChange_symm i j t R) ?_
  intro ω
  have p k := he.trans_le (A.lowerU k ω)
  have q k := he.trans_le (A.lower k ω)
  exact (absChange ht ht' (pair_pos hr (p i) (q i)) (pair_lt hr (p i) (q i))
    (pair_pos hu (p j) (q j)) (pair_lt hu (p j) (q j))).2

theorem ordinary_zero (i j : Bool) (he : 0 < η) (hr : 0 < coord i R) (hu : 0 < coord j R)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Integrable (A.ordinaryFlux i j t) A.P ∧ (∫ ω, A.ordinaryFlux i j t ω ∂A.P) = 0 := by
  have hl := A.logX i he hr
  have hm : Integrable (fun ω => log (coord i (A.Y 0 ω))) A.P :=
    (A.fixed.comp (coord_meas i).log).integrable_snd hl
  have h₁ : Integrable (fun p : A.Ω × A.Ω => log (coord i (A.X p.1))) (A.P.prod A.P) := by
    simpa using hl.mul_prod (integrable_const (μ := A.P) (1:ℝ))
  have h₂ : Integrable (fun p : A.Ω × A.Ω => log (coord i (A.Y 0 p.2))) (A.P.prod A.P) := by
    simpa using (integrable_const (μ := A.P) (1:ℝ)).mul_prod hm
  have hbound (p : A.Ω × A.Ω) : |change i j t (A.X p.1) (A.Y 0 p.2)| ≤ 1 := by
    have hpos (k : Bool) (hk : 0 < coord k R) : 0 < coord k (A.X p.1) := by
      rw [X, coord_msg]
      exact msg_pos hk (he.trans_le (A.lowerU k _)) (he.trans_le (A.lower k _))
    obtain ⟨hi, hi'⟩ := occ_bounds (hpos i hr) (A.positive i 0 p.2)
    obtain ⟨hj, hj'⟩ := occ_bounds (hpos j hu) (A.positive j 0 p.2)
    exact (absChange ht ht' hi hi' hj hj').1
  obtain ⟨hint, hz⟩ := symmetric_zero (A.mx.comp measurable_fst)
    ((A.marked.measY 0).comp measurable_snd) (coord_meas i)
    (prod_swap A.mx (A.marked.measY 0) A.fixed) h₁ h₂ (ch_meas i j t) (change_symm i j t) hbound
  obtain ⟨hi, heq⟩ := JointCampbell.integral A.marked (η,η) (integrand i j t R)
    (integrand_meas i j t R) hint
  exact ⟨hi, heq.trans ((congrArg (d * ·) hz).trans (mul_zero d))⟩
end SpectralEdge.Joint.Data
end
