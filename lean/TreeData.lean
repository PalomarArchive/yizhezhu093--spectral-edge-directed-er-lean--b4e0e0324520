import TreeDefs

/-!
## Two radii on the same Poisson tree

Each mark is obtained by evaluating the two message functions on the
same child subtree. The two functions need only satisfy their recursions
almost surely. Independence of different marks and the equality in law
of incoming and outgoing sums follow from the coordinate construction.
-/

namespace SpectralEdge.TreeSpace
open MeasureTheory ProbabilityTheory JointCampbell Joint
noncomputable section

variable {d η r u : ℝ}

private def marks (f g : Ω → ℝ) (b : Bool) (k : ℕ) (ω : Ω) : Vec :=
  (f (branch (b,k) ω), g (branch (b,k) ω))

private def sums (η : ℝ) (f g : Ω → ℝ) (b : Bool) : Ω → Vec :=
  total (η,η) (count b) (marks f g b)

private theorem sums_eq (η : ℝ) (f g : Ω → ℝ) (b : Bool) (ω : Ω) :
    sums η f g b ω = (branchSum η f b ω, branchSum η g b ω) := by
  ext <;> simp only [sums, total, branchSum, marks, Prod.fst_add, Prod.snd_add,
    Prod.fst_sum, Prod.snd_sum]

private def readMarks (f g : Ω → ℝ) (z : ℕ × (ℕ → Ω)) (k : ℕ) : Vec :=
  (f (z.2 k), g (z.2 k))

private theorem readMarks_meas {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (readMarks f g) :=
  measurable_pi_lambda _ fun k =>
    (hf.prodMk hg).comp ((measurable_pi_apply k).comp measurable_snd)

private def readSums (η : ℝ) (f g : Ω → ℝ) : (ℕ × (ℕ → Ω)) → Vec :=
  total (η,η) Prod.fst (fun k z => readMarks f g z k)

private theorem readSums_meas (η : ℝ) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (readSums η f g) :=
  total_measurable _ measurable_fst fun k =>
    (measurable_pi_apply k).comp (readMarks_meas hf hg)

private theorem marked (hd : 0 ≤ d) (η : ℝ) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Marked (law d) d (count false) (marks f g false) (sums η f g true) where
  hd := hd
  count := count_law hd false
  measN := count_meas false
  measY := fun k => (hf.prodMk hg).comp (branch_meas (false,k))
  measV := (readSums_meas η hf hg).comp (side_meas true)
  iid := (side_iid d false).comp (fun _ ω => (f ω,g ω)) (fun _ => hf.prodMk hg)
  same := fun k => ((branch_law d (false,k)).trans
    (branch_law d (false,0)).symm).comp (hf.prodMk hg)
  independent := by
    have hm : Measurable (fun z : ℕ → Ω => fun k => (f (z k), g (z k))) :=
      measurable_pi_lambda _ fun k => (hf.prodMk hg).comp (measurable_pi_apply k)
    exact (count_branches_indep d false).comp measurable_id hm
  independentV := (sides_independent d).comp
    (measurable_fst.prodMk (readMarks_meas hf hg)) (readSums_meas η hf hg)

variable (hd : 0 ≤ d) (hη : 0 < η) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (pf : ∀ ω, 0 < f ω) (pg : ∀ ω, 0 < g ω)
    (ef : ∀ᵐ ω ∂law d, f ω = Star.msg r (branchSum η f false ω) (branchSum η f true ω))
    (eg : ∀ᵐ ω ∂law d, g ω = Star.msg u (branchSum η g false ω) (branchSum η g true ω))

/-- The measurable recursive solutions yield the full vector-valued
root law, including independence of V from all marks and the count. -/
def coupled : Data d η (r,u) where
  nonneg := hη.le
  Ω := Ω
  P := law d
  N := count false
  Y := marks f g false
  V := sums η f g true
  marked := marked hd η hf hg
  count_int := count_integrable hd false
  mean := count_mean hd false
  positive := by
    intro i k ω
    cases i
    · exact pf (branch (false,k) ω)
    · exact pg (branch (false,k) ω)
  lower := by
    intro i ω
    rw [sums_eq]
    cases i
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (pf (branch (true,k) ω)).le)
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (pg (branch (true,k) ω)).le)
  same := (sides_same d).comp (readSums_meas η hf hg)
  fixed := by
    have he : (fun ω => (f ω, g ω)) =ᵐ[law d]
        fun ω => messages (r,u) (sums η f g false ω) (sums η f g true ω) := by
      filter_upwards [ef, eg] with ω h₁ h₂
      rw [sums_eq, sums_eq, h₁, h₂]
      rfl
    exact (IdentDistrib.of_ae_eq (hf.prodMk hg).aemeasurable he).symm.trans
      ((branch_law d (false,0)).symm.comp (hf.prodMk hg))

theorem val_false (ω : Ω) :
    (coupled hd hη f g hf hg pf pg ef eg).val false ω =
      Star.pair r (branchSum η f false ω) (branchSum η f true ω) := by
  change Star.pair r (sums η f g false ω).1 (sums η f g true ω).1 = _
  rw [sums_eq, sums_eq]

theorem val_true (ω : Ω) :
    (coupled hd hη f g hf hg pf pg ef eg).val true ω =
      Star.pair u (branchSum η g false ω) (branchSum η g true ω) := by
  change Star.pair u (sums η f g false ω).2 (sums η f g true ω).2 = _
  rw [sums_eq, sums_eq]

theorem mean_false :
    (∫ ω, (coupled hd hη f g hf hg pf pg ef eg).val false ω ∂law d) =
      ∫ ω, Star.pair r (branchSum η f false ω) (branchSum η f true ω) ∂law d := by
  exact integral_congr_ae (Filter.Eventually.of_forall (val_false hd hη f g hf hg pf pg ef eg))

theorem mean_true :
    (∫ ω, (coupled hd hη f g hf hg pf pg ef eg).val true ω ∂law d) =
      ∫ ω, Star.pair u (branchSum η g false ω) (branchSum η g true ω) ∂law d := by
  exact integral_congr_ae (Filter.Eventually.of_forall (val_true hd hη f g hf hg pf pg ef eg))

end
end SpectralEdge.TreeSpace
