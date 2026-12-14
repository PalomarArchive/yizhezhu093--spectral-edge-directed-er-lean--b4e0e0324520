module

public import Simplex

/-!
## Auxiliary variational identities; the direct comparison uses LocalCompare

At each endpoint we charge one half of the edge energy and the full
unused-coordinate energy. The associated linear term is an antisymmetric
flux. The only averaging principle needed to make this flux vanish is
invariance of its expectation under reversing the incident edges.

The passage from a random tree to a family of feasible local moves,
the mass-transport equalities and integrability hypotheses are explicit
inputs. No inequality between two objective values is assumed.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Transport

open Real MeasureTheory Variation Finset

/-- One endpoint of the doubled root. The index none is unused weight;
some 0 is the pair edge; the remaining indices are ordinary edges.
The functions x and y are respectively the original and trial weights.
The message X and its neighbors Y are for the original assignment. -/
structure Move (η : ℝ) where
  n : ℕ
  x : Option (Fin (n+1)) → ℝ
  y : Option (Fin (n+1)) → ℝ
  β : Fin (n+1) → ℝ
  X : ℝ
  Y : Fin (n+1) → ℝ
  xp : ∀ i, 0 < x i
  xl : ∀ i, x i < 1
  xs : ∑ i, x i = 1
  yp : ∀ i, 0 < y i
  yl : ∀ i, y i < 1
  ys : ∑ i, y i = 1
  βp : ∀ i, 0 < β i
  Xp : 0 < X
  Yp : ∀ i, 0 < Y i
  ηp : 0 < η
  occupancy : ∀ i, x (some i) * (1 - x (some i)) = β i * X * Y i
  unused : x none = η * X

def edge (β x : ℝ) := (H x + log β * x)/2

def unused (η m : ℝ) := -m * log m + m * log η

def flow (X Y δ : ℝ) := (log X - log Y) / 2 * δ

theorem flow_flip (X Y δ : ℝ) : flow Y X δ = -flow X Y δ := by
  unfold flow
  ring

/-- The edge identity splits the linear coefficient into a local part
and the flux to the neighboring endpoint. -/
theorem edge_change {β X Y x y : ℝ} (hb : 0 < β) (hX : 0 < X) (hY : 0 < Y)
    (h : x*(1-x) = β*X*Y) :
    edge β y - edge β x + remainder x y / 2 =
      (-1 - log X)*(y-x) + flow X Y (y-x) := by
  unfold edge remainder Variation.slope flow
  rw [h, log_mul (mul_pos hb hX).ne' hY.ne', log_mul hb.ne' hX.ne']
  ring

theorem unused_change {η X x y : ℝ} (hη : 0 < η) (hX : 0 < X)
    (hx : 0 < x) (hy : 0 < y) (h : x = η * X) :
    unused η y - unused η x + D x y = (-1 - log X)*(y-x) := by
  unfold unused D
  rw [log_div hy.ne' hx.ne', h, log_mul hη.ne' hX.ne']
  ring

variable {η r u F G : ℝ} {M : ℝ → ℝ}

namespace Move

variable (m : Move η)

def change : ℝ :=
  (∑ i, (edge (m.β i) (m.y (some i)) - edge (m.β i) (m.x (some i)))) +
  (Transport.unused η (m.y none) - Transport.unused η (m.x none))

def cost : ℝ :=
  (∑ i, remainder (m.x (some i)) (m.y (some i)) / 2) + D (m.x none) (m.y none)

def flux : ℝ := ∑ i, flow m.X (m.Y i) (m.y (some i) - m.x (some i))

def reverseFlux : ℝ := ∑ i, flow (m.Y i) m.X (m.y (some i) - m.x (some i))

theorem reverse : m.reverseFlux = -m.flux := by
  simp only [reverseFlux, flux, flow_flip (X := m.X), Finset.sum_neg_distrib]

/-- The simplex tangent estimate applies to all coordinates *together*;
the edge remainders need not be individually nonnegative. -/
theorem cost_nonneg : 0 ≤ m.cost := by
  have h := simplex_tangent m.x m.y m.xp m.xl m.xs m.yp m.yl m.ys
  rw [Fintype.sum_option] at h
  have h₀ := unused_extra (m.xp none) (m.xl none) (m.yp none) (m.yl none)
  unfold cost
  rw [← Finset.sum_div]
  linarith only [h, h₀]

/-- Feasibility makes the sum of all local increments zero, including
the increment of the unused coordinate. -/
theorem conservation :
    (∑ i, (m.y (some i) - m.x (some i))) + (m.y none - m.x none) = 0 := by
  have h := m.xs
  have h' := m.ys
  rw [Fintype.sum_option] at h h'
  rw [Finset.sum_sub_distrib]
  linarith only [h, h']

/-- Local change = linear term (flux) minus a nonnegative cost. -/
theorem expansion : m.change + m.cost = m.flux := by
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ =>
    edge_change (y := m.y (some i)) (m.βp i) m.Xp (m.Yp i) (m.occupancy i))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  have hm := unused_change m.ηp m.Xp (m.xp none) (m.yp none) m.unused
  have hc := congrArg (fun z : ℝ => (-1-log m.X)*z) m.conservation
  unfold change cost flux
  linarith only [hs, hm, hc]

end Move

/-- The two endpoint simplices at a root. They share one pair edge,
in both assignments. Its coefficient is r², and all others equal one. -/
structure Root (η r : ℝ) where
  plus : Move η
  minus : Move η
  coeff₁ : ∀ i, plus.β i = if i = 0 then r^2 else 1
  coeff₂ : ∀ i, minus.β i = if i = 0 then r^2 else 1
  old_pair : plus.x (some 0) = minus.x (some 0)
  new_pair : plus.y (some 0) = minus.y (some 0)
  across₁ : plus.Y 0 = minus.X
  across₂ : minus.Y 0 = plus.X

namespace Root

variable (z : Root η r)

def change := z.plus.change + z.minus.change
def cost := z.plus.cost + z.minus.cost
def flux := z.plus.flux + z.minus.flux
def reverseFlux := z.plus.reverseFlux + z.minus.reverseFlux

theorem reverse : z.reverseFlux = -z.flux := by
  unfold reverseFlux flux
  rw [Move.reverse, Move.reverse, neg_add]

theorem expansion : z.change + z.cost = z.flux := by
  unfold change cost flux
  rw [add_add_add_comm, Move.expansion, Move.expansion]

theorem cost_nonneg : 0 ≤ z.cost := add_nonneg z.plus.cost_nonneg z.minus.cost_nonneg

/-- The pair has both endpoints at the root, so it already cancels before
mass transport is applied to the ordinary edges. -/
theorem pair_cancellation :
    flow z.plus.X (z.plus.Y 0) (z.plus.y (some 0) - z.plus.x (some 0)) +
    flow z.minus.X (z.minus.Y 0) (z.minus.y (some 0) - z.minus.x (some 0)) = 0 := by
  rw [z.across₁, z.across₂, z.new_pair, z.old_pair, flow_flip z.plus.X z.minus.X,
    add_neg_cancel]

end Root

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

/-- A single feasible change, from an interior resolvent assignment with
value J to an interior competitor with value K. The last two fields are
identities of averages, not a stationarity or maximality hypothesis.
The reversed flow is the same endpoint statistic with endpoints exchanged. -/
structure Test (ν : Measure Ω) (η r J K : ℝ) where
  root : Ω → Root η r
  int_change : Integrable (fun ω => (root ω).change) ν
  int_flux : Integrable (fun ω => (root ω).flux) ν
  objective : (∫ ω, (root ω).change ∂ν) = K - J
  transport : (∫ ω, (root ω).flux ∂ν) = ∫ ω, (root ω).reverseFlux ∂ν

namespace Test

variable {J K : ℝ} (A : Test ν η r J K)

theorem flux_zero : (∫ ω, (A.root ω).flux ∂ν) = 0 := by
  have h := A.transport
  simp only [Root.reverse, integral_neg] at h
  linarith only [h]

/-- Exact stationary loss identity, with integrability justified by
the two signed, integrable terms in the local expansion. -/
theorem stationary : J - K = ∫ ω, (A.root ω).cost ∂ν := by
  have h (ω : Ω) : (A.root ω).cost = (A.root ω).flux - (A.root ω).change :=
    eq_sub_of_add_eq' (A.root ω).expansion
  simp only [h, integral_sub A.int_flux A.int_change, A.flux_zero, A.objective]
  ring

include A in
theorem maximality : K ≤ J := by
  rw [← sub_nonneg, A.stationary]
  exact integral_nonneg fun ω => (A.root ω).cost_nonneg

end Test

/-- The transfer is affine, so taking the mean commutes with it. -/
theorem mean_raised [IsProbabilityMeasure ν] {p : Ω → ℝ} (hi : Integrable p ν)
    (t : ℝ) :
    (∫ ω, raised (p ω) t ∂ν) = raised (∫ ω, p ω ∂ν) t := by
  have hc : Integrable (fun _ : Ω => (1:ℝ)) ν := integrable_const _
  have hs : Integrable (fun ω => 1 - p ω) ν := hc.sub hi
  unfold raised
  rw [integral_add hi (hs.const_mul t), integral_const_mul, integral_sub hc hi,
    integral_const, probReal_univ, one_smul]


/-! ### Identifying the cost of a trial transfer -/

/-- Changes of the designated pair coordinate, the ordinary edges and
the unused coordinate when a fraction t is transferred. -/
structure Transfer (m : Move η) (t : ℝ) : Prop where
  pair : m.y (some 0) = raised (m.x (some 0)) t
  ordinary : ∀ i : Fin m.n, m.y (some i.succ) = (1-t)*m.x (some i.succ)
  unused : m.y none = (1-t)*m.x none

def Move.ordinary (m : Move η) (t : ℝ) : ℝ :=
  ∑ i : Fin m.n, remainder (m.x (some i.succ)) ((1-t)*m.x (some i.succ))

theorem Transfer.cost {m : Move η} {t : ℝ} (h : Transfer m t) :
    m.cost = (remainder (m.x (some 0)) (raised (m.x (some 0)) t) +
      m.ordinary t) / 2 + D (m.x none) ((1-t)*m.x none) := by
  unfold Move.cost Move.ordinary
  rw [← Finset.sum_div, Fin.sum_univ_succ, h.pair, h.unused]
  simp only [h.ordinary]

/-- Count all ordinary edges once, from the outgoing root. -/
def Root.weights (z : Root η r) : Weights where
  n := z.plus.n
  p := z.plus.x (some 0)
  q := fun i => z.plus.x (some i.succ)
  m := z.plus.x none
  m' := z.minus.x none
  pp := z.plus.xp _
  p1 := z.plus.xl _
  qp := fun _ => z.plus.xp _
  q1 := fun _ => z.plus.xl _
  mp := z.plus.xp _
  mp' := z.minus.xp _
  m1 := (z.minus.xl _).le
  budget := by
    have hs := z.plus.xs
    rw [Fintype.sum_option, Fin.sum_univ_succ] at hs
    exact (add_comm _ _).trans hs

/-- Two half charges on ordinary edges differ from a single outgoing
charge by half the incoming minus outgoing remainder. -/
theorem Root.transfer_cost {z : Root η r} {t : ℝ}
    (hp : Transfer z.plus t) (hm : Transfer z.minus t) :
    z.cost = loss z.weights t + (z.minus.ordinary t - z.plus.ordinary t) / 2 := by
  rw [Root.cost, hp.cost, hm.cost, ← z.old_pair]
  unfold loss
  dsimp only [Root.weights]
  change (remainder (z.plus.x (some 0)) (raised (z.plus.x (some 0)) t) + z.plus.ordinary t) / 2 +
      D (z.plus.x none) ((1 - t) * z.plus.x none) +
    ((remainder (z.plus.x (some 0)) (raised (z.plus.x (some 0)) t) + z.minus.ordinary t) / 2 +
      D (z.minus.x none) ((1 - t) * z.minus.x none)) =
    remainder (z.plus.x (some 0)) (raised (z.plus.x (some 0)) t) + z.plus.ordinary t +
      D (z.plus.x none) ((1 - t) * z.plus.x none) + D (z.minus.x none) ((1 - t) * z.minus.x none) +
    (z.minus.ordinary t - z.plus.ordinary t) / 2
  ring

/-- Only the mass transport of the ordinary remainders is left to use.
In particular, no identity between the expected loss and the difference
of the two objective values is a hypothesis. -/
theorem Test.trial_loss {J K t : ℝ} (A : Test ν η r J K)
    (W : Ω → Weights) (hw : ∀ ω, (A.root ω).weights = W ω)
    (hp : ∀ ω, Transfer (A.root ω).plus t)
    (hm : ∀ ω, Transfer (A.root ω).minus t)
    (hi : Integrable (fun ω => (A.root ω).minus.ordinary t) ν)
    (ho : Integrable (fun ω => (A.root ω).plus.ordinary t) ν)
    (hl : Integrable (fun ω => loss (W ω) t) ν)
    (htr : (∫ ω, (A.root ω).minus.ordinary t ∂ν) =
      ∫ ω, (A.root ω).plus.ordinary t ∂ν) :
    J - K = ∫ ω, loss (W ω) t ∂ν := by
  rw [A.stationary]
  have h (ω : Ω) :
      (A.root ω).cost = loss (W ω) t +
        ((A.root ω).minus.ordinary t - (A.root ω).plus.ordinary t) / 2 := by
    rw [Root.transfer_cost (hp ω) (hm ω), hw]
  have hi' : Integrable (fun ω =>
      (A.root ω).minus.ordinary t - (A.root ω).plus.ordinary t) ν := hi.sub ho
  simp only [h, integral_add hl (hi'.div_const 2), integral_div, integral_sub hi ho,
    htr, sub_self, zero_div, add_zero]


/-- Root-level description of the trial assignment at the first radius.
The transport here is the incoming/outgoing identity applied to one
specified function of the ordinary edge weights. -/
structure Trial {J K : ℝ} (A : Test ν η r J K) (W : Ω → Weights)
    (t newMean : ℝ) : Prop where
  baseline : ∀ ω, (A.root ω).weights = W ω
  plus : ∀ ω, Transfer (A.root ω).plus t
  minus : ∀ ω, Transfer (A.root ω).minus t
  mean : newMean = ∫ ω, (A.root ω).plus.y (some 0) ∂ν
  incoming : Integrable (fun ω => (A.root ω).minus.ordinary t) ν
  outgoing : Integrable (fun ω => (A.root ω).plus.ordinary t) ν
  int_loss : Integrable (fun ω => loss (W ω) t) ν
  transport : (∫ ω, (A.root ω).minus.ordinary t ∂ν) =
    ∫ ω, (A.root ω).plus.ordinary t ∂ν

theorem Trial.mean_change [IsProbabilityMeasure ν] {J K t newMean : ℝ}
    {A : Test ν η r J K} {W : Ω → Weights} (T : Trial A W t newMean)
    (hi : Integrable (fun ω => (W ω).p) ν)
    (hf : (∫ ω, (W ω).p ∂ν) = F) : newMean = raised F t := by
  have h (ω : Ω) : (A.root ω).plus.y (some 0) = raised (W ω).p t := by
    rw [(T.plus ω).pair, ← T.baseline ω]
    rfl
  simp only [T.mean, h, mean_raised hi, hf]

/-- A common family of strictly positive feasible assignments. At both
radii each feasible competitor admits a local test from the corresponding
resolvent assignment. This is enough even though the full variational
principle also allows assignments on the simplex boundary. -/
structure Input (r u F G : ℝ) (M : ℝ → ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  η : ℝ
  W : Ω → Weights
  P : Problem
  a : P.A
  b : P.A
  trial : ℝ → P.A
  first : P.mean a = F
  second : P.mean b = G
  baseline : (∫ ω, (W ω).p ∂ν) = F
  int_pair : Integrable (fun ω => (W ω).p) ν
  interior : P.A → Prop
  valid₁ : interior a
  valid₂ : interior b
  valid_trial : ∀ t : ℝ, 0 < t → t < 1/2 → interior (trial t)
  test₁ : ∀ c, interior c → Test ν η r (P.J r a) (P.J r c)
  test₂ : ∀ c, interior c → Test ν η u (P.J u b) (P.J u c)
  transfer : ∀ (t : ℝ) (ht : 0 < t) (ht' : t < 1/2),
    Trial (test₁ (trial t) (valid_trial t ht ht')) W t (P.mean (trial t))
  moment_int : ∀ α : ℝ, 0 < α → α < 1 → Integrable (fun ω => (W ω).p ^ (-α)) ν
  moment : ∀ α : ℝ, 0 < α → α < 1 → (∫ ω, (W ω).p ^ (-α) ∂ν) = M α

attribute [instance] Input.space Input.prob

namespace Input

variable (A : Input r u F G M)

theorem maximum₁ (c : A.P.A) (hc : A.interior c) : A.P.J r c ≤ A.P.J r A.a :=
  (A.test₁ c hc).maximality

theorem maximum₂ (c : A.P.A) (hc : A.interior c) : A.P.J u c ≤ A.P.J u A.b :=
  (A.test₂ c hc).maximality

/-- Supply the two extremality inequalities, the affine update of the
pair mean, and the exact loss identity to the strict comparison proof. -/
def compare : Variation.Comparison r u F G M where
  Ω := A.Ω
  ν := A.ν
  W := A.W
  P := A.P
  a := A.a
  b := A.b
  trial := A.trial
  first := A.first
  second := A.second
  optimal₁ := A.maximum₁ A.b A.valid₂
  optimal₂ := fun t ht ht' => A.maximum₂ _ (A.valid_trial t ht ht')
  change := fun t ht ht' => (A.transfer t ht ht').mean_change A.int_pair A.baseline
  stationary := by
    intro t ht ht'
    have T := A.transfer t ht ht'
    exact (A.test₁ _ (A.valid_trial t ht ht')).trial_loss A.W T.baseline T.plus T.minus
      T.incoming T.outgoing T.int_loss T.transport
  loss_int := fun t ht ht' => (A.transfer t ht ht').int_loss
  moment_int := A.moment_int
  moment := A.moment

end Input


end SpectralEdge.Transport
end

