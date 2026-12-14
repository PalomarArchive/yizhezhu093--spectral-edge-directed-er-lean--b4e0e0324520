module

public import JointProjection
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
## Independent directed Poisson trees

A vertex is a finite word of directed child indices. At every possible
vertex we sample two counts, independently of all other coordinates.
The labels on nonexistent branches are unused. Each descendant is the
restriction of this array to a disjoint block of coordinates.
-/

@[expose] public section

namespace SpectralEdge.TreeSpace
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

abbrev Letter := Bool × ℕ
abbrev Address := List Letter × Bool
abbrev Ω := Address → ℕ

/-- The sign distinguishes the incoming and outgoing count at a vertex. -/
def count (b : Bool) (ω : Ω) : ℕ := ω ([], b)

def below (a : Letter) (j : Address) : Address := (a :: j.1, j.2)

/-- The whole marked process rooted at child a. -/
def branch (a : Letter) (ω : Ω) : Ω := fun j => ω (below a j)

theorem count_meas (b : Bool) : Measurable (count b) := measurable_pi_apply _

theorem branch_meas (a : Letter) : Measurable (branch a) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (below a j)

private def info (S : Set Address) : MeasurableSpace Ω :=
  ⨆ j ∈ S, MeasurableSpace.comap (fun ω : Ω => ω j) inferInstance

private theorem info_mono {S T : Set Address} (h : S ⊆ T) : info S ≤ info T :=
  iSup_mono fun _ => iSup_mono' fun hj => ⟨h hj, le_rfl⟩

private theorem eval_info {S : Set Address} {j : Address} (h : j ∈ S) :
    Measurable[info S] (fun ω : Ω => ω j) := by
  rw [measurable_iff_comap_le, info]
  exact le_iSup_of_le j (le_iSup_of_le h le_rfl)

private theorem branch_info {S : Set Address} {a : Letter}
    (h : ∀ j, below a j ∈ S) : Measurable[info S] (branch a) :=
  @measurable_pi_lambda Ω Address (fun _ => ℕ) (info S) _ _ fun j => eval_info (h j)

variable {P : Measure Ω}

private theorem info_indep (hp : iIndepFun (fun j (ω : Ω) => ω j) P)
    {S T : Set Address} (hst : Disjoint S T) : Indep (info S) (info T) P :=
  indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) hp.iIndep hst

private theorem disjoint_indep (hp : iIndepFun (fun j (ω : Ω) => ω j) P)
    {S T : Set Address} (hst : Disjoint S T)
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hf : Measurable[info S] f) (hg : Measurable[info T] g) :
    IndepFun f g P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (info_indep hp hst) hf.comap_le) hg.comap_le

private theorem block_indep [IsProbabilityMeasure P] (hp : iIndepFun (fun j (ω : Ω) => ω j) P)
    {ι β : Type} [MeasurableSpace β] (S : ι → Set Address)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (f : ι → Ω → β) (hf : ∀ i, Measurable[info (S i)] (f i)) : iIndepFun f P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let T := ⋃ j ∈ s, S j
    have hst : Disjoint (S i) T := by
      refine Set.disjoint_left.mpr ?_
      intro j hj ht
      obtain ⟨k, hk, hjk⟩ := Set.mem_iUnion₂.mp ht
      exact Set.disjoint_left.mp (hd (show i ≠ k from fun e => hi (e.symm ▸ hk))) hj hjk
    have hm : MeasurableSet[info T] (⋂ j ∈ s, f j ⁻¹' E j) := by
      apply MeasurableSet.biInter (Finset.countable_toSet s)
      intro j hj
      have hsub : S j ⊆ T := fun _ hx => Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩
      exact info_mono hsub _ ((hf j) (hE _ (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    rw [(Indep_iff _ _ _).mp (info_indep hp hst) _ _ ((hf i)
      (hE _ (Finset.mem_insert_self _ _))) hm]
    rw [ih (fun j hj => hE _ (Finset.mem_insert_of_mem hj))]

private theorem branch_indep_of [IsProbabilityMeasure P]
    (hp : iIndepFun (fun j (ω : Ω) => ω j) P) : iIndepFun branch P := by
  refine block_indep hp (fun a => Set.range (below a)) ?_ branch
    (fun a => branch_info fun j => ⟨j,rfl⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  apply hij
  exact (List.cons.inj (congrArg Prod.fst hv)).1.symm

private theorem side_info_count (b : Bool) {S : Set Address} (h : ([], b) ∈ S) :
    Measurable[info S] (count b) := eval_info h

/-- Independent Poisson labels on every count coordinate. The rate
is the nonnegative part of d; the formulas below use d ≥ 0. -/
def law (d : ℝ) : Measure Ω :=
  Measure.infinitePi (fun _ : Address => poissonMeasure d.toNNReal)

instance (d : ℝ) : IsProbabilityMeasure (law d) := by
  unfold law
  infer_instance

theorem coordinate_map (d : ℝ) (j : Address) :
    (law d).map (fun ω => ω j) = poissonMeasure d.toNNReal := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  have h := Measure.infinitePi_pi (fun _ : Address => poissonMeasure d.toNNReal)
    (s := {j}) (t := fun _ => s) (fun _ _ => hs)
  simpa only [law, Set.pi_def, Finset.coe_singleton, Set.biInter_singleton, Finset.prod_singleton,
    Function.eval] using h

theorem coordinates_independent (d : ℝ) :
    iIndepFun (fun j (ω : Ω) => ω j) (law d) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E hE
  have h := Measure.infinitePi_pi (fun _ : Address => poissonMeasure d.toNNReal)
    (s := s) (t := E) hE
  rw [Set.pi_def] at h
  refine h.trans (Finset.prod_congr rfl (fun i hi => ?_))
  rw [← coordinate_map d i, Measure.map_apply (measurable_pi_apply i) (hE i hi)]

theorem branch_independent (d : ℝ) : iIndepFun branch (law d) :=
  branch_indep_of (coordinates_independent d)

private theorem infinite_product_law {ι α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {X : ι → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hm : ∀ i, P.map (X i) = μ) :
    P.map (fun ω i => X i ω) = Measure.infinitePi (fun _ : ι => μ) := by
  apply Measure.eq_infinitePi
  intro s E hE
  have he : MeasurableSet (Set.pi (s : Set ι) E) := MeasurableSet.pi
    (Finset.countable_toSet s) (fun i _ => hE i)
  rw [Measure.map_apply (measurable_pi_iff.mpr hX) he, Set.pi_def]
  simp only [Set.preimage_iInter]
  refine (hi.measure_inter_preimage_eq_mul s (fun i _ => hE i)).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [← hm i, Measure.map_apply (hX i) (hE i)]

theorem branch_map (d : ℝ) (a : Letter) : (law d).map (branch a) = law d := by
  have hi : Function.Injective (below a) := by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    simpa [below] using h
  exact infinite_product_law (poissonMeasure d.toNNReal)
    (fun j => measurable_pi_apply (below a j))
    ((coordinates_independent d).precomp hi) (fun j => coordinate_map d (below a j))

theorem branch_law (d : ℝ) (a : Letter) :
    IdentDistrib (branch a) id (law d) (law d) :=
  ⟨(branch_meas a).aemeasurable, measurable_id.aemeasurable,
    by rw [branch_map, Measure.map_id]⟩

theorem count_branch_indep (d : ℝ) (b : Bool) (a : Letter) :
    IndepFun (count b) (branch a) (law d) := by
  refine disjoint_indep (coordinates_independent d)
    (S := {([], b)}) (T := Set.range (below a)) ?_ (side_info_count _ rfl)
    (branch_info (fun j => ⟨j,rfl⟩))
  simp [Set.disjoint_left, below]

theorem count_map (d : ℝ) (b : Bool) :
    (law d).map (count b) = poissonMeasure d.toNNReal :=
  coordinate_map d ([],b)

theorem count_law {d : ℝ} (hd : 0 ≤ d) (b : Bool) (n : ℕ) :
    (law d).real {ω | count b ω = n} =
      Real.exp (-d) * d^n / (n.factorial : ℝ) := by
  have h := Measure.map_apply (μ := law d) (count_meas b) (measurableSet_singleton n)
  rw [count_map, poissonMeasure, Measure.sum_apply _ (measurableSet_singleton n)] at h
  rw [tsum_eq_single n (fun k hk => by simp [Measure.dirac_apply' _ (measurableSet_singleton n), hk])] at h
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton n),
    Set.indicator_of_mem (Set.mem_singleton n), Pi.one_apply, mul_one] at h
  change ENNReal.ofReal (Real.exp (-↑d.toNNReal) * ↑d.toNNReal ^ n / ↑n.factorial) =
    law d {ω | count b ω = n} at h
  rw [measureReal_def, ← h, ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal d hd]

private theorem count_lintegral {d : ℝ} (hd : 0 ≤ d) (b : Bool) :
    (∫⁻ ω, ENNReal.ofReal (count b ω : ℝ) ∂law d) = ENNReal.ofReal d := by
  let Q := (law d).map (count b)
  have hprob : IsProbabilityMeasure Q := by
    unfold Q
    rw [count_map]
    infer_instance
  have hmass : (∑' n, Q {n}) = 1 := by
    simpa using (lintegral_countable' (μ := Q) (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  have hrec (n : ℕ) :
      ENNReal.ofReal ((n+1 : ℕ) : ℝ) * Q {n+1} = ENNReal.ofReal d * Q {n} := by
    have hl (m : ℕ) : Q.real {m} = Real.exp (-d) * d^m / (m.factorial : ℝ) := by
      rw [measureReal_def, show Q = (law d).map (count b) from rfl,
        Measure.map_apply (count_meas b) (measurableSet_singleton m)]
      exact count_law hd b m
    have hr : ((n+1 : ℕ) : ℝ) * Q.real {n+1} = d * Q.real {n} := by
      rw [hl, hl, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hc : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hp := congrArg ENNReal.ofReal hr
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hd,
      ofReal_measureReal, ofReal_measureReal] at hp
    exact hp
  have hm : Measurable (fun n : ℕ => ENNReal.ofReal (n : ℝ)) := .of_discrete
  rw [← lintegral_map hm (count_meas b), lintegral_countable', tsum_eq_zero_add' ENNReal.summable]
  change ENNReal.ofReal ((0 : ℕ) : ℝ) * Q {0} +
    ∑' n, ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * Q {n+1} = _
  simp only [Nat.cast_zero, ENNReal.ofReal_zero, zero_mul, zero_add, hrec,
    ENNReal.tsum_mul_left, hmass, mul_one]

theorem count_integrable {d : ℝ} (hd : 0 ≤ d) (b : Bool) :
    Integrable (fun ω => (count b ω : ℝ)) (law d) := by
  have hm : Measurable (fun n : ℕ => (n : ℝ)) := .of_discrete
  refine ⟨(hm.comp (count_meas b)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Nat.cast_nonneg _),
    count_lintegral hd]
  exact ENNReal.ofReal_lt_top

theorem count_mean {d : ℝ} (hd : 0 ≤ d) (b : Bool) :
    (∫ ω, (count b ω : ℝ) ∂law d) = d := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (count_integrable hd b).aestronglyMeasurable, count_lintegral hd, ENNReal.toReal_ofReal hd]

/-- Both count coordinates at the root are independent of the entire
family of descendant trees, not merely of each individual tree. -/
theorem root_independent (d : ℝ) :
    IndepFun (fun ω => (count false ω, count true ω))
      (fun ω a => branch a ω) (law d) := by
  let S : Set Address := {j | j.1 = []}
  refine disjoint_indep (coordinates_independent d) (S := S) (T := Sᶜ)
    disjoint_compl_right ?_ ?_
  · exact (side_info_count false (S := S) rfl).prodMk (side_info_count true rfl)
  · exact @measurable_pi_lambda Ω Letter (fun _ => Ω) (info Sᶜ) _ _
      (fun a => branch_info (fun j => by simp [S, below]))

theorem counts_independent (d : ℝ) : IndepFun (count false) (count true) (law d) :=
  (coordinates_independent d).indepFun (i := ([],false)) (j := ([],true)) (by simp)

/-- All information used on one side of the root: the count and its
sequence of potential child subtrees. -/
def side (b : Bool) (ω : Ω) : ℕ × (ℕ → Ω) :=
  (count b ω, fun i => branch (b,i) ω)

theorem side_meas (b : Bool) : Measurable (side b) :=
  (count_meas b).prodMk (measurable_pi_iff.mpr fun i => branch_meas (b,i))

theorem side_iid (d : ℝ) (b : Bool) :
    iIndepFun (fun i : ℕ => branch (b,i)) (law d) :=
  (branch_independent d).precomp (g := fun i : ℕ => (b,i))
    (fun _ _ e => (Prod.mk.inj e).2)

theorem count_branches_indep (d : ℝ) (b : Bool) :
    IndepFun (count b) (fun ω i => branch (b,i) ω) (law d) := by
  let S : Set Address := {j | j.1 = []}
  refine disjoint_indep (coordinates_independent d) (S := S) (T := Sᶜ)
    disjoint_compl_right (side_info_count b rfl) ?_
  exact @measurable_pi_lambda Ω ℕ (fun _ => Ω) (info Sᶜ) _ _
    (fun i => branch_info (fun j => by simp [S, below]))

private def direction (j : Address) : Bool :=
  match j.1 with
  | [] => j.2
  | a :: _ => a.1

private theorem side_info (b : Bool) :
    Measurable[info {j | direction j = b}] (side b) := by
  let S := {j | direction j = b}
  have hN : Measurable[info S] (count b) := side_info_count b rfl
  exact hN.prodMk (@measurable_pi_lambda Ω ℕ (fun _ => Ω) (info S) _ _
    (fun i => branch_info (fun j => rfl)))

theorem sides_independent (d : ℝ) : IndepFun (side false) (side true) (law d) := by
  refine disjoint_indep (coordinates_independent d) ?_ (side_info false) (side_info true)
  exact Set.disjoint_left.mpr fun _ hf ht => Bool.false_ne_true
    ((show direction _ = false from hf).symm.trans ht)

theorem side_map (d : ℝ) (b : Bool) :
    (law d).map (side b) =
      (poissonMeasure d.toNNReal).prod (Measure.infinitePi (fun _ : ℕ => law d)) := by
  have hm : Measurable (fun ω (i : ℕ) => branch (b,i) ω) :=
    measurable_pi_iff.mpr (fun i => branch_meas (b,i))
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    (count_meas b).aemeasurable hm.aemeasurable).mp (count_branches_indep d b)
  rw [count_map, infinite_product_law (law d) (fun i : ℕ => branch_meas (b,i))
    (side_iid d b) (fun i => branch_map d (b,i))] at he
  exact he

theorem sides_same (d : ℝ) : IdentDistrib (side false) (side true) (law d) (law d) :=
  ⟨(side_meas false).aemeasurable, (side_meas true).aemeasurable,
    by rw [side_map, side_map]⟩

end
end SpectralEdge.TreeSpace
