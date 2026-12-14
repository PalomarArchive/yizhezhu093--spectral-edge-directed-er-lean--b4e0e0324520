module

public import JointCampbell
public import Flux

/-! ## Coupled recursion at two radii

The two coordinates refer to radii on the same branches. There is
no independence assumption between the coordinates of a mark. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Joint
open MeasureTheory ProbabilityTheory JointCampbell Star
def coord (i : Bool) (x : Vec) : ℝ := if i then x.2 else x.1
theorem coord_meas (i : Bool) : Measurable (coord i) := by
  cases i
  · exact measurable_fst
  · exact measurable_snd

def messages (R U V : Vec) : Vec := (msg R.1 U.1 V.1, msg R.2 U.2 V.2)
theorem coord_msg (i : Bool) (R U V : Vec) :
    coord i (messages R U V) = msg (coord i R) (coord i U) (coord i V) := by cases i <;> rfl
theorem coord_sub (i : Bool) (U V : Vec) :
    coord i (U-V) = coord i U - coord i V := by cases i <;> rfl

structure Data (d η : ℝ) (R : Vec) where
  nonneg : 0 ≤ η
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  N : Ω → ℕ
  Y : ℕ → Ω → Vec
  V : Ω → Vec
  marked : Marked P d N Y V
  count_int : Integrable (fun ω => (N ω : ℝ)) P
  mean : (∫ ω, (N ω : ℝ) ∂P) = d
  positive : ∀ i k ω, 0 < coord i (Y k ω)
  lower : ∀ i ω, η ≤ coord i (V ω)
  same : IdentDistrib (total (η,η) N Y) V P P
  fixed : IdentDistrib (fun ω => messages R (total (η,η) N Y ω) (V ω)) (Y 0) P P

attribute [instance] Data.space Data.prob
namespace Data
variable {d η : ℝ} {R : Vec} (A : Data d η R)
def U := total (η,η) A.N A.Y
def X (ω : A.Ω) := messages R (A.U ω) (A.V ω)
def val (i : Bool) (ω : A.Ω) := pair (coord i R) (coord i (A.U ω)) (coord i (A.V ω))
theorem mu : Measurable A.U := total_measurable _ A.marked.measN A.marked.measY
theorem mv : Measurable A.V := A.marked.measV
theorem sum (i : Bool) (ω : A.Ω) :
    coord i (A.U ω) = η + ∑ k ∈ Finset.range (A.N ω), coord i (A.Y k ω) := by
  cases i <;> simp [coord, U, total, Prod.fst_sum, Prod.snd_sum]
theorem lowerU (i : Bool) (ω : A.Ω) : η ≤ coord i (A.U ω) := by
  rw [A.sum]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (A.positive i k ω).le)

end Data
end SpectralEdge.Joint
end
