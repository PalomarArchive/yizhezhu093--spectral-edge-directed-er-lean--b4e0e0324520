module

public import TreeCauchy
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
## The limiting message is a measurable function of the marked tree

We work pointwise on every tree satisfying a linear degree envelope.
On the exceptional set where the logarithms fail to converge we choose
the initial value; this choice does not affect the recursion on good trees.
-/

@[expose] public section

namespace SpectralEdge.TreeSpace
open Real Finset Star Filter Topology MeasureTheory
noncomputable section

variable {r η K : ℝ} {ω : Ω}

def convergent (r η : ℝ) : Set Ω :=
  {ω | ∃ x, Tendsto (fun n => log (iter r η n ω)) atTop (𝓝 x)}

private lemma convergent_meas (r η : ℝ) : MeasurableSet (convergent r η) :=
  measurableSet_exists_tendsto (l := atTop) (f := fun n ω => log (iter r η n ω))
    (fun n => (iter_meas r η n).log)

open Classical in
def logLimit (r η : ℝ) (ω : Ω) :=
  if ω ∈ convergent r η then limUnder atTop (fun n => log (iter r η n ω))
  else log (1/η)

def limit (r η : ℝ) (ω : Ω) : ℝ := exp (logLimit r η ω)

theorem limit_meas (r η : ℝ) : Measurable (limit r η) := by
  classical
  apply Measurable.exp
  let f (n : ℕ) (ω : Ω) :=
    if ω ∈ convergent r η then log (iter r η n ω) else log (1/η)
  apply measurable_of_tendsto_metrizable (f := f)
    (fun n => (iter_meas r η n).log.ite (convergent_meas r η) measurable_const)
  refine tendsto_pi_nhds.mpr fun ω => ?_
  by_cases h : ω ∈ convergent r η
  · simp only [f, logLimit, if_pos h]
    exact tendsto_nhds_limUnder h
  · simp only [f, logLimit, if_neg h]
    exact tendsto_const_nhds

private theorem iter_converges (hr : 0 < r) (he : 0 < η) (h : ω ∈ convergent r η) :
    Tendsto (fun n => iter r η n ω) atTop (𝓝 (limit r η ω)) := by
  have hl : Tendsto (fun n => log (iter r η n ω)) atTop (𝓝 (logLimit r η ω)) := by
    rw [logLimit, if_pos h]
    exact tendsto_nhds_limUnder h
  simpa only [Real.exp_log (iter_bounds hr he _ _).1, limit] using hl.rexp

theorem limit_bounds (hr : 0 < r) (he : 0 < η) (ω : Ω) :
    0 < limit r η ω ∧ limit r η ω ≤ 1/η := by
  refine ⟨exp_pos _, ?_⟩
  by_cases h : ω ∈ convergent r η
  · exact le_of_tendsto (iter_converges hr he h)
      (Eventually.of_forall fun n => (iter_bounds hr he n ω).2)
  · rw [limit, logLimit, if_neg h, exp_log (div_pos one_pos he)]

theorem iter_tendsto (hr : 0 < r) (he : 0 < η) (hK : 0 < K) (h : Good K ω) :
    Tendsto (fun n => iter r η n ω) atTop (𝓝 (limit r η ω)) :=
  iter_converges hr he (cauchySeq_tendsto_of_complete (iter_cauchy hr he hK h))

private theorem shift (hK : 0 < K) {k n : ℕ} (h : GoodAt K (k+1) n ω) :
    GoodAt (2*K) k n ω := by
  induction n generalizing k ω with
  | zero =>
    intro b
    refine (h b).trans ?_
    rw [Nat.cast_succ]
    linarith only [mul_nonneg hK.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  | succ n ih =>
    exact fun b i hi => ih (h b i hi)

/-- A present child inherits a linear degree envelope. -/
theorem Good.branch_good (h : Good K ω) (hK : 0 < K) {b : Bool} {i : ℕ}
    (hi : i < count b ω) : Good (2*K) (branch (b,i) ω) :=
  fun n => shift hK (h (n+1) b i hi)

theorem branchSum_tendsto (hr : 0 < r) (he : 0 < η) (hK : 0 < K) (h : Good K ω)
    (b : Bool) :
    Tendsto (fun n => branchSum η (iter r η n) b ω) atTop
      (𝓝 (branchSum η (limit r η) b ω)) := by
  apply Tendsto.const_add
  refine tendsto_finsetSum _ fun i hi => ?_
  exact iter_tendsto hr he (by positivity : 0 < 2*K) (h.branch_good hK (mem_range.mp hi))

/-- The limit satisfies the two-sided recursion on every tree obeying
a linear degree envelope. The same labeled tree works for all radii. -/
theorem limit_eq (hr : 0 < r) (he : 0 < η) (hK : 0 < K) (h : Good K ω) :
    limit r η ω = msg r (branchSum η (limit r η) false ω) (branchSum η (limit r η) true ω) := by
  have hu := branchSum_tendsto hr he hK h false
  have hv := branchSum_tendsto hr he hK h true
  have hp (b : Bool) : 0 < branchSum η (limit r η) b ω :=
    he.trans_le (branchSum_lower (fun w => (limit_bounds hr he w).1) η b ω)
  have hden := add_pos (sq_pos_of_pos hr) (mul_pos (hp false) (hp true))
  have hn := (iter_tendsto hr he hK h).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hn (hv.div ((hu.mul hv).const_add (r^2)) hden.ne')

end
end SpectralEdge.TreeSpace
