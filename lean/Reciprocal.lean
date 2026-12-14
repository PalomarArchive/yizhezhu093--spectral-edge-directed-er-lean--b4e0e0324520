module

public import CompactProduct
public import Cavity

/-!
## Endpoint events by a continuous mapping

Use the reciprocal form X=(U+s/V)⁻¹ on the compact extended half-line.
Addition is continuous on this space; multiplication of two varying
extended variables is never needed. In particular the two mixed
configurations (0,∞) and (∞,0) have well-defined images.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Reciprocal
open MeasureTheory ProbabilityTheory Filter Topology CompactProduct Cavity
open scoped ENNReal

abbrev K := ℝ≥0∞

variable {s d η F : ℝ}

def T (s : ℝ) (p : K × K) : K :=
  (p.1 + ENNReal.ofReal s * p.2⁻¹)⁻¹

theorem continuous_T (s : ℝ) : Continuous (T s) :=
  (continuous_fst.add ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    continuous_snd.inv)).inv

theorem T_top (hs : 0 < s) (p : K × K) :
    T s p = ∞ ↔ p.1 = 0 ∧ p.2 = ∞ := by
  have h := (ENNReal.ofReal_pos.mpr hs).ne'
  simp [T, ENNReal.inv_eq_top, h, ENNReal.inv_eq_zero]

theorem T_nonzero (hs : 0 < s) (p : K × K) :
    T s p ≠ 0 ↔ p.1 ≠ ∞ ∧ p.2 ≠ 0 := by
  have h := (ENNReal.ofReal_pos.mpr hs).ne'
  simp [T, ENNReal.inv_eq_zero, ENNReal.add_eq_top, ENNReal.mul_eq_top, h,
    ENNReal.inv_eq_top]

theorem finite_T (hs : 0 < s) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T s (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (message s x y) := by
  rcases hy.eq_or_lt with h | h
  · subst y
    simp [T, message, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne']
  have hv : 0 < x + s*y⁻¹ := by positivity
  have eq : message s x y = (x + s*y⁻¹)⁻¹ := by
    unfold message
    field_simp
    ring
  rw [eq, ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_add hx (by positivity),
    ENNReal.ofReal_mul hs.le, ENNReal.ofReal_inv_of_pos h]
  rfl

def push (s : ℝ) (μ : ProbabilityMeasure K) : ProbabilityMeasure K :=
  (iid μ).map (T s)

theorem continuous_push (s : ℝ) : Continuous (push s) :=
  (ProbabilityMeasure.continuous_map (continuous_T s)).comp continuous_iid

def Udist (L : Law d s η F) : ProbabilityMeasure K :=
  ⟨L.P.map (fun ω => ENNReal.ofReal (L.U ω)),
    (Measure.isProbabilityMeasure_map_iff L.measU.ennreal_ofReal.aemeasurable).mpr inferInstance⟩

def Xdist (L : Law d s η F) : ProbabilityMeasure K :=
  ⟨L.P.map (fun ω => ENNReal.ofReal (L.X ω)),
    (Measure.isProbabilityMeasure_map_iff L.X_meas.ennreal_ofReal.aemeasurable).mpr inferInstance⟩

theorem recursion (hs : 0 < s) (L : Law d s η F) :
    Xdist L = push s (Udist L) := by
  let g := fun x : ℝ => ENNReal.ofReal x
  let UV := fun ω => (g (L.U ω), g (L.V ω))
  have hg : Measurable g := measurable_id.ennreal_ofReal
  have hu : Measurable (g ∘ L.U) := hg.comp L.measU
  have hv : Measurable (g ∘ L.V) := hg.comp L.measV
  have hid : L.P.map UV = (iid (Udist L) : Measure (K × K)) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp
      (L.independent.comp hg hg)
    rw [← (L.same.comp hg).map_eq] at h
    exact h
  apply Subtype.ext
  change L.P.map (fun ω => ENNReal.ofReal (L.X ω)) =
    (iid (Udist L) : Measure (K × K)).map (T s)
  have hm : Measurable UV := hu.prodMk hv
  rw [← hid, Measure.map_map (continuous_T s).measurable hm]
  exact congrArg (fun f => L.P.map f)
    (funext fun ω => (finite_T hs (L.nonnegU ω) (L.nonnegV ω)).symm)

/-- The limit is a push-forward of two independent copies, not just
a pair of arbitrary variables having the same marginal law. -/
theorem limit_recursion {ι : Type*} {p : Filter ι} [p.NeBot] {e f : ι → ℝ}
    {L : ∀ i, Law d s (e i) (f i)} {μ ν : ProbabilityMeasure K} (hs : 0 < s)
    (hu : Tendsto (fun i => Udist (L i)) p (𝓝 μ))
    (hx : Tendsto (fun i => Xdist (L i)) p (𝓝 ν)) :
    ν = push s μ := by
  simp only [recursion hs] at hx
  exact tendsto_nhds_unique hx ((continuous_push s).continuousAt.tendsto.comp hu)

theorem masses (hs : 0 < s) {μ ν : ProbabilityMeasure K} (h : ν = push s μ) :
    (ν : Measure K) {∞} = (μ : Measure K) {0} * (μ : Measure K) {∞} ∧
    (ν : Measure K) {0}ᶜ = (μ : Measure K) {∞}ᶜ * (μ : Measure K) {0}ᶜ := by
  have ht : (T s) ⁻¹' {∞} = ({0} : Set K) ×ˢ ({∞} : Set K) := by
    ext p
    exact T_top hs p
  have hn : (T s) ⁻¹' {0}ᶜ = ({∞} : Set K)ᶜ ×ˢ ({0} : Set K)ᶜ := by
    ext p
    exact T_nonzero hs p
  subst ν
  rw [push, ProbabilityMeasure.toMeasure_map]
  simp only [iid, Measure.map_apply (continuous_T s).measurable
    (measurableSet_singleton _), Measure.map_apply (continuous_T s).measurable
    (measurableSet_singleton _).compl, ht, hn]
  exact ⟨Measure.prod_prod _ _, Measure.prod_prod _ _⟩

end SpectralEdge.Reciprocal
end
