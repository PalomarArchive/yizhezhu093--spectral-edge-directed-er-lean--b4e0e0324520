module

public import PlantFailure
public import BottomEpoch

/-! # The two-stage height process on a planted matrix -/

@[expose] public section

namespace SpectralEdge.Plant
open MeasureTheory Finset Function Matrix SingularUpdate Bernoulli
noncomputable section
open scoped Classical

variable {n : ℕ}

/-- The plan is deterministic after the acceptance tags and base
array have been fixed. The two fresh arrays at each vertex are
integrated under the product measure on Grid n. -/
structure Plan (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  I : Finset (Fin n)
  A : Finset (Fin n)
  base : Ω n
  z : ℂ
  m : ℕ
  N : ℕ
  L : ℕ
  H : ℕ
  r : ℕ
  κ : ℝ
  b : ℕ → ℕ → ℝ

namespace Plan

variable (P : Plan n)

def M (x : Grid n) (t : ℕ) := stream P.σ P.I P.A P.base P.z (P.m+t) x

def attempt (t j : ℕ) : Prop :=
  P.N ≤ t ∨ (t < P.N - P.L ∧ (P.N-t)/16 < j)

def Spread (x : Grid n) : Prop :=
  ∀ t < P.N+P.H, ∀ j ≤ P.r+t, P.attempt t j → ∀ h : P.m+t+1 ≤ n,
    spreadCol (P.M x t) j (embed P.σ (P.m+t) (by omega)) P.I P.κ (P.b t j) ∧
    spreadRow (P.M x t) (column (P.M x (t+1))) j (embed P.σ (P.m+t+1) h) P.I P.κ (P.b t j)

def threshold (n N : ℕ) (K : ℝ) (t j : ℕ) :=
  if t<N then Real.exp (-K*Real.sqrt ((n:ℝ)/j)) else Real.exp (-K*Real.sqrt n)

theorem threshold_pos (n N : ℕ) (K : ℝ) (t j : ℕ) : 0 < threshold n N K t j := by
  unfold threshold
  split <;> exact Real.exp_pos _

def fail (t j : ℕ) : Set (Grid n) :=
  failures P.σ P.I P.A P.base P.z (P.m+t) j P.κ (P.b t j)

/-- On a history where the spread condition itself has failed, the
corresponding test is waived. Only on histories with spread do we
interpret a downward transition as a bound for the singular values. -/
def height : ℕ → Grid n → ℕ
  | 0, _ => P.r
  | t+1, x =>
    let j := height t x
    if P.attempt t j ∧ x ∉ P.fail t j then j-1 else j+1

theorem up (t : ℕ) (x : Grid n) : P.height (t+1) x ≤ P.height t x + 1 := by
  rw [height]
  split <;> omega

theorem growth (t : ℕ) (x : Grid n) : P.height t x ≤ P.r+t := by
  induction t with
  | zero => simp [height]
  | succ t ih => exact (P.up t x).trans (Nat.succ_le_succ ih)

theorem previous {t u : ℕ} (h : P.m+t+1 ≤ n) (hu : u ≤ t)
    (x : Grid n) (y : Fin n → Bool) (a : Bool) :
    P.height u (update x (embed P.σ (P.m+t+1) h 0,a) y) = P.height u x := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hu' : u < t := by omega
    simp only [height, ih hu'.le, fail,
      failures_old P.σ P.I P.A P.base P.z h (Nat.add_lt_add_left hu' P.m)]
    congr 1

theorem down_event {t j : ℕ} (ha : P.attempt t j) (x : Grid n)
    (hx : P.height t x = j) (hy : j-1 < P.height (t+1) x) : x ∈ P.fail t j := by
  by_contra hn
  rw [height] at hy
  simp only [hx,ha,hn,not_false_eq_true,and_self,if_true,lt_self_iff_false] at hy

variable (μ : Index n → Measure (Fin n → Bool)) [∀ i, IsProbabilityMeasure (μ i)]
  {d a : ℝ} {t : ℕ}

structure Rate (t : ℕ) (a d : ℝ) : Prop where
  room : P.m+t+1 ≤ n
  fresh : embed P.σ (P.m+t+1) room 0 ∈ P.A
  disjoint : Disjoint P.I P.A
  kappa : 0 < P.κ
  pos : 0 < d
  small : d ≤ (n:ℝ)/2
  controlled : ∀ side, Controlled (μ (embed P.σ (P.m+t+1) room 0,side)) d
  drift : a^8 * (8000 / Real.sqrt (P.κ*d)) ≤ 1

theorem down (h : P.Rate μ t a d) (j : ℕ) (ha : P.attempt t j) (hb : 0 < P.b t j)
    (E : Set (Grid n))
    (he : ∀ side x y, update x (embed P.σ (P.m+t+1) h.room 0,side) y ∈ E ↔ x ∈ E) :
    a^8 * (Measure.pi μ).real {x | x ∈ E ∧ P.height t x = j ∧
      j-1 < P.height (t+1) x} ≤ (Measure.pi μ).real {x | x ∈ E ∧ P.height t x = j} := by
  let F := {x | x ∈ E ∧ P.height t x = j}
  have hf : ∀ side x y, update x (embed P.σ (P.m+t+1) h.room 0,side) y ∈ F ↔ x ∈ F := by
    intro side x y
    simp only [F,Set.mem_setOf_eq,he,P.previous h.room le_rfl]
  have hm := failure_bound P.σ P.I P.A P.base P.z μ j h.room h.disjoint h.fresh
    h.kappa hb h.pos h.small h.controlled F hf
  have hs : {x | x ∈ E ∧ P.height t x = j ∧ j-1 < P.height (t+1) x} ⊆ F ∩ P.fail t j :=
    fun x hx => ⟨⟨hx.1,hx.2.1⟩,P.down_event ha x hx.2.1 hx.2.2⟩
  apply le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono hs).trans hm) (by positivity))
  rw [← mul_assoc]
  exact mul_le_of_le_one_left measureReal_nonneg h.drift

/-- Both drift estimates, with the optional restart event made
measurable by the resampling invariance of all earlier heights. -/
theorem epochs {D q c : ℝ} (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hl : 4 ≤ P.L) (hn : P.L ≤ P.N) (hh : 8*P.L ≤ P.H) (hr : 4*P.r ≤ P.N+1)
    (hb : ∀ t j, P.attempt t j → 0 < P.b t j)
    (h1 : ∀ t < P.N - P.L, P.Rate μ t a D)
    (h2 : ∀ t < P.H, P.Rate μ (P.N+t) c q) :
    Bottom.Epochs (Measure.pi μ) P.height (fun _ => Set.univ) P.N P.L P.H a c := by
  refine ⟨ha,hc,hl,hn,hh,fun _ _ => hr,fun _ _ => Set.Subset.rfl,
    fun t _ x _ => P.up t x,?_,?_⟩
  · intro t ht j hj
    have hat : P.attempt t j := Or.inr ⟨ht,hj⟩
    exact P.down μ (h1 _ ht) j hat (hb _ _ hat) Set.univ (fun _ _ _ => Iff.rfl)
  · intro t ht j
    have hat : P.attempt (P.N+t) j := Or.inl (Nat.le_add_right _ _)
    have ht' := h2 _ ht
    let E := {x | P.height P.N x ≤ 2*P.L}
    have he : ∀ side x y, update x (embed P.σ (P.m+(P.N+t)+1) ht'.room 0,side)
        y ∈ E ↔ x ∈ E := by
      intro side x y
      simp only [E,Set.mem_setOf_eq,P.previous ht'.room (Nat.le_add_right P.N t)]
    unfold Bottom.Down Bottom.restart
    have hdown := P.down μ ht' j hat (hb _ _ hat) E he
    refine le_trans (le_of_eq ?_) (hdown.trans (le_of_eq ?_))
    · congr 2; ext x; simp only [E, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq, Nat.add_assoc]
    · congr 1; ext x; simp only [E, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq]

end Plan
end
end SpectralEdge.Plant
