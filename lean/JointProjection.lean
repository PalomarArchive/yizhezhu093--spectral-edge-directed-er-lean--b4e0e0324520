import Joint

/-!
## Projection of the coupled process to either radius

Each coordinate inherits the scalar compound Poisson recursion and the
independence of the two branch sums. Independence between the coordinates
of a single mark is never used.
-/

namespace SpectralEdge.Joint.Data
open MeasureTheory ProbabilityTheory JointCampbell
noncomputable section

variable {d η : ℝ} {R : Vec} (A : Data d η R)

/-- The entire count-and-mark process is independent of V, hence so is
the two-coordinate sum U. -/
theorem independent : IndepFun A.U A.V A.P := by
  let g := total (η,η) (Prod.fst : ℕ × (ℕ → Vec) → ℕ)
    (fun i z => z.2 i)
  have hg : Measurable g := total_measurable _ measurable_fst
    (fun i => (measurable_pi_apply i).comp measurable_snd)
  exact A.marked.independentV.comp hg measurable_id

private theorem mark_law (i : Bool) (k : ℕ) :
    IdentDistrib (fun ω => coord i (A.V ω) /
        ((coord i R)^2 + coord i (A.U ω) * coord i (A.V ω)))
      (fun ω => coord i (A.Y k ω)) A.P A.P := by
  have he := (A.fixed.trans (A.marked.same k).symm).comp (coord_meas i)
  simp only [Function.comp_def, coord_msg] at he
  exact he

/-- Scalar data extracted from one coordinate of the coupled process. -/
def sample (i : Bool) : Moment.Samples d ((coord i R)^2) η where
  Ω := A.Ω
  P := A.P
  U := fun ω => coord i (A.U ω)
  V := fun ω => coord i (A.V ω)
  measU := (coord_meas i).comp A.mu
  measV := (coord_meas i).comp A.mv
  nonnegU := fun ω => A.nonneg.trans (A.lowerU i ω)
  nonnegV := fun ω => A.nonneg.trans (A.lower i ω)
  independent := A.independent.comp (coord_meas i) (coord_meas i)
  same := A.same.comp (coord_meas i)
  N := A.N
  Y := fun k ω => coord i (A.Y k ω)
  measN := A.marked.measN
  count_int := A.count_int
  count_mean := A.mean
  mark_nonneg := fun k ω => (A.positive i k ω).le
  mark_indep := fun k => A.marked.independent.comp measurable_id
    ((coord_meas i).comp (measurable_pi_apply k))
  mark_law := A.mark_law i
  sum_U := A.sum i

/-- The remaining scalar root hypotheses follow from the joint law
and the formula for the mean pair weight at this radius. -/
theorem root (i : Bool) {F : ℝ} (hf : (∫ ω, A.val i ω ∂A.P) = F) :
    PoissonRoot (A.sample i) F where
  count := A.marked.count
  measurable := fun k => (coord_meas i).comp (A.marked.measY k)
  iid := A.marked.iid.comp (fun _ => coord i) (fun _ => coord_meas i)
  independent := A.marked.independent.comp measurable_id
    (measurable_pi_lambda (fun (y : ℕ → Vec) (k : ℕ) => coord i (y k))
      (fun k => (coord_meas i).comp (measurable_pi_apply k)))
  radial := hf

/-- The marks are bounded by 1/η almost surely, so a finite mean
Poisson count also controls each branch sum. -/
theorem intU (i : Bool) (he : 0 < η) (hr : 0 < coord i R) :
    Integrable (fun ω => coord i (A.U ω)) A.P :=
  Campbell.u_int (A.sample i) (sq_pos_of_pos hr) he



end
end SpectralEdge.Joint.Data
