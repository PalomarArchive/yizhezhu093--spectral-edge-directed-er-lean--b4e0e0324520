module

public import Transport

/-!
## Comparison at one endpoint

The endpoint has one unused coordinate, one pair edge, and n ordinary
edges. Every assignment below lives on precisely the same finite index set.
The linear terms are kept as explicit fluxes until the averaging step.
-/

@[expose] public section

namespace SpectralEdge.LocalCompare
open Transport Variation Real
noncomputable section

structure Feasible (n : ℕ) where
  x : Option (Fin (n+1)) → ℝ
  xp : ∀ i, 0 < x i
  xl : ∀ i, x i < 1
  xs : ∑ i, x i = 1

structure Optimal (n : ℕ) (η r : ℝ) extends Feasible n where
  X : ℝ
  Y : Fin (n+1) → ℝ
  Xp : 0 < X
  Yp : ∀ i, 0 < Y i
  occupancy : ∀ i, x (some i) * (1 - x (some i)) =
    (if i = 0 then r^2 else 1) * X * Y i
  unused : x none = η * X

variable {n : ℕ} {η r u t α : ℝ}

def Optimal.flux (a : Optimal n η r) (b : Feasible n) : ℝ :=
  ∑ i, flow a.X (a.Y i) (b.x (some i) - a.x (some i))

/-- Transfer the fraction t of every non-pair coordinate to the pair. -/
def Feasible.trial (a : Feasible n) (t : ℝ) (ht : 0 < t) (ht' : t < 1/2) :
    Feasible n where
  x i := (1-t) * a.x i + (if i = some 0 then t else 0)
  xp := by
    intro i
    have hp := mul_pos (show 0 < 1-t by linarith) (a.xp i)
    split_ifs
    · exact add_pos hp ht
    · exact add_pos_of_pos_of_nonneg hp le_rfl
  xl := by
    intro i
    have hp := mul_lt_mul_of_pos_left (a.xl i) (show 0 < 1-t by linarith)
    split_ifs <;> linarith
  xs := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, a.xs]
    simp

theorem Feasible.trial_pair (a : Feasible n) (ht : 0 < t) (ht' : t < 1/2) :
    (a.trial t ht ht').x (some 0) = raised (a.x (some 0)) t := by
  simp only [trial, if_true, raised]
  ring

theorem Feasible.trial_ordinary (a : Feasible n) (ht : 0 < t) (ht' : t < 1/2)
    (i : Fin n) :
    (a.trial t ht ht').x (some i.succ) = (1-t)*a.x (some i.succ) := by
  simp [trial]

theorem Feasible.trial_unused (a : Feasible n) (ht : 0 < t) (ht' : t < 1/2) :
    (a.trial t ht ht').x none = (1-t)*a.x none := by
  simp [trial]

/-- The only coefficients depending on the radius are those of pair edges. -/
def Feasible.energy (a : Feasible n) (η r : ℝ) :=
  (∑ i : Fin (n+1), edge (if i = 0 then r^2 else 1) (a.x (some i))) +
  Transport.unused η (a.x none)

lemma Feasible.energy_gap (a : Feasible n) (hr : 0 < r) (hu : 0 < u) :
    a.energy η u - a.energy η r = log (u/r) * a.x (some 0) := by
  unfold energy
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, log_div hu.ne' hr.ne']
  simp only [if_true, Fin.succ_ne_zero, if_false]
  unfold edge
  rw [log_pow, log_pow]
  norm_num
  ring

def Optimal.move (a : Optimal n η r) (b : Feasible n) (hr : 0 < r) (hη : 0 < η) :
    Move η where
  n := n
  x := a.x
  y := b.x
  β i := if i = 0 then r^2 else 1
  X := a.X
  Y := a.Y
  xp := a.xp
  xl := a.xl
  xs := a.xs
  yp := b.xp
  yl := b.xl
  ys := b.xs
  βp := by intro i; split_ifs <;> positivity
  Xp := a.Xp
  Yp := a.Yp
  ηp := hη
  occupancy := a.occupancy
  unused := a.unused

theorem Optimal.expansion (a : Optimal n η r) (b : Feasible n)
    (hr : 0 < r) (hη : 0 < η) :
    b.energy η r - a.energy η r + (a.move b hr hη).cost = a.flux b := by
  have he := (a.move b hr hη).expansion
  rw [Move.change, Finset.sum_sub_distrib] at he
  rw [Feasible.energy, Feasible.energy, add_sub_add_comm]
  exact he

theorem Optimal.change_le (a : Optimal n η r) (b : Feasible n)
    (hr : 0 < r) (hη : 0 < η) :
    b.energy η r - a.energy η r ≤ a.flux b := by
  rw [← a.expansion b hr hη]
  exact le_add_of_nonneg_right (a.move b hr hη).cost_nonneg

/-- Only half an edge cost is charged to each endpoint; the unused
coordinate is charged in full. The entire non-pair budget is at most one. -/
theorem cost_le {m : Move η} (h : Transfer m t) (ht : 0 < t) (ht' : t < 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    m.cost ≤ (2*t^2 + t^(1+α)/α * (m.x (some 0))^(-α))/2 := by
  have ht₁ : t < 1 := by linarith
  have hq : m.ordinary t ≤ (∑ i : Fin m.n, m.x (some i.succ)) * t^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => edge_shrink_cost (m.xp _) (m.xl _) ht ht₁
  have hs := m.xs
  rw [Fintype.sum_option, Fin.sum_univ_succ] at hs
  have hs' : (∑ i : Fin m.n, m.x (some i.succ)) + 2 * m.x none ≤ 2 := by
    linarith only [hs, m.xp (some 0), m.xl none]
  have hp := raise_cost (m.xp (some 0)) (m.xl _) ht ht₁ ha ha'.le
  rw [h.cost, Real.rpow_add ht, Real.rpow_one]
  linarith only [hp, hq, shrink_cost (m.xp none) ht₁,
    mul_le_mul_of_nonneg_right hs' (sq_nonneg t), sq_nonneg t]

/-- The exact identity behind (6.10)-(6.11). At a single endpoint the
remaining signed terms vanish only after taking the expectation. -/
theorem three_gaps (hr : 0 < r) (hu : 0 < u) (he : 0 < η)
    (a : Optimal n η r) (b : Optimal n η u) (c : Feasible n) :
    log (u/r)*(c.x (some 0) - b.x (some 0)) -
      (a.flux b.toFeasible + b.flux c - a.flux c) =
    (a.move c hr he).cost - (a.move b.toFeasible hr he).cost - (b.move c hu he).cost := by
  rw [mul_sub, ← c.energy_gap (η := η) hr hu, ← b.energy_gap (η := η) hr hu]
  linarith only [a.expansion b.toFeasible hr he, b.expansion c hu he, a.expansion c hr he]

/-- Three local moves compare two radii. The terms independent of the
radius cancel exactly. No expectation or transport assertion is used here. -/
theorem bound (hr : 0 < r) (hu : 0 < u) (hη : 0 < η)
    (ht : 0 < t) (ht' : t < 1/2) (ha : 0 < α) (ha' : α < 1)
    (a : Optimal n η r) (b : Optimal n η u) :
    let c := a.toFeasible.trial t ht ht'
    log (u / r) * (c.x (some 0) - b.x (some 0)) ≤
      a.flux b.toFeasible + b.flux c - a.flux c +
      ((2*t^2 + t^(1+α)/α * (a.x (some 0))^(-α))/2) := by
  let c := a.toFeasible.trial t ht ht'
  have htr : Transfer (a.move c hr hη) t :=
    ⟨a.trial_pair ht ht', a.trial_ordinary ht ht', a.trial_unused ht ht'⟩
  have hc : (a.move c hr hη).cost ≤ (2*t^2 + t^(1+α)/α * (a.x (some 0))^(-α))/2 :=
    cost_le htr ht ht' ha ha'
  change log (u / r) * (c.x (some 0) - b.x (some 0)) ≤
    a.flux b.toFeasible + b.flux c - a.flux c +
    ((2*t^2 + t^(1+α)/α * (a.x (some 0))^(-α))/2)
  have eq := three_gaps hr hu hη a b c
  linarith only [eq, hc, (a.move b.toFeasible hr hη).cost_nonneg,
    (b.move c hu hη).cost_nonneg]

end
end SpectralEdge.LocalCompare
