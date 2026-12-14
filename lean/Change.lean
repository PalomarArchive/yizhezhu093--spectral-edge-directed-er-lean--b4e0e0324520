module

public import Joint

@[expose] public section

noncomputable section
namespace SpectralEdge.Joint
open MeasureTheory ProbabilityTheory Star JointCampbell Transport Real

def pairChange (i j : Bool) (t : ℝ) (R V U : Vec) :=
  (1-t)*pair (coord j R) (coord j U) (coord j V) + t -
    pair (coord i R) (coord i U) (coord i V)
def change (i j : Bool) (t : ℝ) (x y : Vec) :=
  (1-t)*occ (coord j x) (coord j y) - occ (coord i x) (coord i y)

theorem pair_symm (r U V : ℝ) : pair r U V = pair r V U := by
  rw [pair, pair, mul_comm U V]
theorem occ_symm (x y : ℝ) : occ x y = occ y x := by
  rw [occ, occ, mul_comm x y]
theorem pairChange_symm (i j : Bool) (t : ℝ) (R V U : Vec) :
    pairChange i j t R V U = pairChange i j t R U V := by
  unfold pairChange
  rw [pair_symm (coord j R) (coord j U), pair_symm (coord i R) (coord i U)]
theorem change_symm (i j : Bool) (t : ℝ) (x y : Vec) : change i j t x y = change i j t y x := by
  unfold change
  rw [occ_symm (coord j x), occ_symm (coord i x)]

theorem pc_meas (i j : Bool) (t : ℝ) (R : Vec) :
    Measurable (fun z : Vec × Vec => pairChange i j t R z.1 z.2) := by
  have h (k : Bool) : Measurable (fun z : Vec × Vec =>
      pair (coord k R) (coord k z.2) (coord k z.1)) :=
    measurable_const.div (measurable_const.add (((coord_meas k).comp measurable_snd).mul
       ((coord_meas k).comp measurable_fst)))
  exact ((measurable_const.mul (h j)).add measurable_const).sub (h i)

theorem ch_meas (i j : Bool) (t : ℝ) :
    Measurable (fun z : Vec × Vec => change i j t z.1 z.2) := by
  have h (k : Bool) : Measurable (fun z : Vec × Vec => occ (coord k z.1) (coord k z.2)) := by
    have b := ((coord_meas k).comp (measurable_fst (β := Vec))).mul
      ((coord_meas k).comp measurable_snd)
    exact b.div (measurable_const.add b)
  exact (measurable_const.mul (h j)).sub (h i)

theorem msgs_meas (R : Vec) : Measurable (fun z : Vec × Vec => messages R z.1 z.2) := by
  have h (k : Bool) : Measurable (fun z : Vec × Vec =>
      msg (coord k R) (coord k z.1) (coord k z.2)) :=
    ((coord_meas k).comp measurable_snd).div (measurable_const.add
      (((coord_meas k).comp measurable_fst).mul ((coord_meas k).comp measurable_snd)))
  simpa only [coord, Bool.false_eq_true, if_false, if_true, messages] using
    (h false).prodMk (h true)

def integrand (i j : Bool) (t : ℝ) (R S V y : Vec) :=
  flow (coord i (messages R S V)) (coord i y) (change i j t (messages R S V) y)

theorem integrand_meas (i j : Bool) (t : ℝ) (R : Vec) :
    Measurable (fun z : Vec × Vec × Vec => integrand i j t R z.1 z.2.1 z.2.2) := by
  have hm : Measurable (fun z : Vec × Vec × Vec => messages R z.1 z.2.1) :=
    (msgs_meas R).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hy : Measurable (fun z : Vec × Vec × Vec => z.2.2) := measurable_snd.comp measurable_snd
  have hflow : Measurable (fun p : (ℝ × ℝ) × ℝ => flow p.1.1 p.1.2 p.2) := by
    unfold flow
    exact (((measurable_fst.comp measurable_fst).log.sub
      (measurable_snd.comp measurable_fst).log).div_const 2).mul measurable_snd
  exact hflow.comp ((((coord_meas i).comp hm).prodMk ((coord_meas i).comp hy)).prodMk
    ((ch_meas i j t).comp (hm.prodMk hy)))

variable {t a b : ℝ}
theorem absChange (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    |(1-t)*b-a| ≤ 1 ∧ |(1-t)*b+t-a| ≤ 1 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ht') hb.le
  have h₂ := mul_le_of_le_one_right (sub_nonneg.mpr ht') hb'.le
  constructor <;> rw [abs_le] <;> constructor <;> linarith
end SpectralEdge.Joint
end
