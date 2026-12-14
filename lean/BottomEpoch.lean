module

public import BottomWalk

/-!
## Two epochs of the singular-value walk

N denotes the length of the initial epoch, L its terminal stretch
without a drift guarantee, and H the length of the final epoch.
The second drift bound is imposed only after a good start, an event
already measurable when the second epoch begins. No independence of
the two epochs is used.
-/

@[expose] public section

namespace SpectralEdge.Bottom
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N L H : ℕ} {a b : ℝ}
  {X : ℕ → Ω → ℕ} {G : ℕ → Set Ω}

/-- A finite-space version of Lemma 9.1 of Sah et al., indexed from
zero with N+1 observations. In terms of the error probability p=a⁻⁸,
the bound on the right is 2 p^(j/2). -/
theorem walk_tail (ha : 2 ≤ a) (hs : ∀ ω, 4 * X 0 ω ≤ N+1)
    (hu : ∀ t < N, ∀ ω, X (t+1) ω ≤ X t ω + 1)
    (hd : ∀ t < N, ∀ j : ℕ, (N-t)/8 ≤ j →
      a^8 * P.real {ω | X t ω = j ∧ j-1 < X (t+1) ω} ≤ P.real {ω | X t ω = j})
    (j : ℕ) : P.real {ω | j ≤ X N ω} ≤ 2/a^(4*j) := by
  have hw : Walk P X (fun _ => Set.univ) N N a := by
    refine ⟨ha,le_rfl,fun ω _ => hs ω,fun _ _ => Set.Subset.rfl,fun t ht ω _ => hu t ht ω,?_⟩
    intro t ht i hi
    simpa [Down] using hd t ht i (by omega)
  simpa using hw.terminal j

/-- Histories of the second epoch retain the height check made at
its start. This event cannot involve future steps of the walk. -/
def restart (X : ℕ → Ω → ℕ) (G : ℕ → Set Ω) (N L t : ℕ) :=
  G (N+t) ∩ {ω | X N ω ≤ 2*L}

/-- Conditions on the two-stage process. G is the event of passing all
regularity checks made so far. -/
structure Epochs (P : Measure Ω) (X : ℕ → Ω → ℕ) (G : ℕ → Set Ω)
    (N L H : ℕ) (a b : ℝ) : Prop where
  firstBase : 2 ≤ a
  secondBase : 2 ≤ b
  cutoff : 4 ≤ L
  length : L ≤ N
  room : 8*L ≤ H
  start : ∀ ω ∈ G 0, 4*X 0 ω ≤ N+1
  keep : ∀ t < N+H, G (t+1) ⊆ G t
  up : ∀ t < N+H, ∀ ω ∈ G (t+1), X (t+1) ω ≤ X t ω + 1
  first : ∀ t < N-L, ∀ j, (N-t)/16 < j → Down P a X G t j
  second : ∀ t < H, ∀ j, Down P b (fun u => X (N+u)) (restart X G N L) t j

namespace Epochs

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem first_walk (h : Epochs P X G N L H a b) : Walk P X G N (N-L) a := by
  refine ⟨h.firstBase,Nat.sub_le _ _,h.start,fun t _ => h.keep t (by omega),
    fun t _ => h.up t (by omega),?_⟩
  intro t ht j hj
  have := h.cutoff
  exact h.first t ht j (by omega)

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem second_walk (h : Epochs P X G N L H a b) :
    Walk P (fun t => X (N+t)) (restart X G N L) H H b := by
  refine ⟨h.secondBase,le_rfl,?_,?_,?_,fun t ht j _ => h.second t ht j⟩
  · intro ω hω
    have hh := h.room
    have h0 : X N ω ≤ 2*L := hω.2
    simp only [Nat.add_zero]
    omega
  · intro t ht ω hω
    exact ⟨h.keep (N+t) (by omega) hω.1,hω.2⟩
  · intro t ht ω hω
    exact h.up (N+t) (by omega) ω hω.1

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
private theorem past (h : Epochs P X G N L H a b) {ω : Ω} (hw : ω ∈ G (N+H))
    (t : ℕ) (ht : t ≤ N+H) : ω ∈ G t := by
  induction ht using Nat.decreasingInduction with
  | self => exact hw
  | of_succ t ht ih => exact h.keep t ht ih

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
private theorem grow (h : Epochs P X G N L H a b) {ω : Ω} (hw : ω ∈ G (N+H))
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N+H) : X t ω ≤ X s ω + (t-s) := by
  induction t,hst using Nat.le_induction with
  | base => simp
  | succ t ht' ih =>
    have hi := ih (by omega)
    have hstep := h.up t ht ω (h.past hw _ ht)
    omega

/-- The second epoch starts with height at most 2L outside an event
of probability at most a^(-3L) and the exceptional regularity event. -/
theorem terminal (h : Epochs P X G N L H a b) :
    P.real {ω | X (N+H) ω ≠ 0} ≤
      P.real (G (N+H))ᶜ + 1/a^(3*L) + 2/b^4 := by
  have h1 := h.first_walk.cutoff h.length
  have h2 := h.second_walk.terminal 1
  apply le_trans _ (add_le_add (add_le_add le_rfl h1) h2)
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  refine measureReal_mono ?_
  intro ω hω
  change X (N+H) ω ≠ 0 at hω
  by_cases hg : ω ∈ G (N+H)
  · by_cases hc : L < X (N-L) ω
    · exact Or.inl (Or.inr ⟨h.past hg _ (by omega),hc⟩)
    · have hx := h.grow hg (Nat.sub_le N L) (Nat.le_add_right N H)
      exact Or.inr ⟨⟨hg,show X N ω ≤ 2*L by omega⟩,Nat.one_le_iff_ne_zero.mpr hω⟩
  · exact Or.inl (Or.inl hg)
end Epochs

/-- The second drift may converge to one arbitrarily slowly. It is
enough that L and its exponential weight b both diverge. -/
theorem two_stage_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Finite (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, ℕ → Ω n → ℕ} {G : ∀ n, ℕ → Set (Ω n)}
    {N L H : ℕ → ℕ} {b : ℕ → ℝ}
    (ha : 2 ≤ a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop atTop)
    (hG : Tendsto (fun n => P n (G n (N n+H n))ᶜ) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Epochs (P n) (X n) (G n) (N n) (L n) (H n) a (b n)) :
    Tendsto (fun n => P n {ω | X n (N n+H n) ω ≠ 0}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1/a^(3*L n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < a by linarith)).comp ?_)
    exact tendsto_atTop_mono (f := L) (fun n => by omega) hL
  have h2 : Tendsto (fun n => 2/(b n)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hb)
  have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hG).add h1
  have h4 := ENNReal.tendsto_ofReal (h3.add h2)
  simp only [ENNReal.toReal_zero,zero_add,ENNReal.ofReal_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),Function.comp_apply]
    using ENNReal.ofReal_le_ofReal hn.terminal

end
end SpectralEdge.Bottom
