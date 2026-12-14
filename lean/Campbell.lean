module

public import Bridge

/-!
## The compound Poisson size-bias formula

The root has the law of η plus a Poisson sum of iid messages. We derive
its size-biased expectation by applying exchangeability only to finite
vectors, then shifting the index in an absolutely convergent series.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.Campbell
open MeasureTheory ProbabilityTheory Filter Topology

variable {d s η F C : ℝ} {S : Moment.Samples d s η}

/-- Each mark is bounded by 1/η on a common event of full measure. -/
theorem marks_bound (S : Moment.Samples d s η) (hs : 0 < s) (hη : 0 < η) :
    ∀ᵐ ω ∂S.P, ∀ i, S.Y i ω ≤ 1 / η := by
  rw [ae_all_iff]
  intro i
  exact (S.mark_law i).ae_snd (p := fun x => x ≤ 1 / η) measurableSet_Iic
    (Eventually.of_forall fun ω => S.x_bound hs hη ω (S.u_lower ω))

/-- The finite-mean count controls the sum of marks. -/
theorem u_int (S : Moment.Samples d s η) (hs : 0 < s) (hη : 0 < η) :
    Integrable S.U S.P := by
  apply ((integrable_const η).add (S.count_int.mul_const (1 / η))).mono'
    S.measU.aestronglyMeasurable
  filter_upwards [marks_bound S hs hη] with ω h
  rw [Real.norm_eq_abs, abs_of_nonneg (S.nonnegU ω), S.sum_U ω]
  simp only [Pi.add_apply]
  apply add_le_add le_rfl
  exact (Finset.sum_le_sum (s := Finset.range (S.N ω)) (fun i _ => h i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- The fixed-size vector of the first k marks has the same law after a
permutation of its coordinates. -/
theorem marks_swap (h : PoissonRoot S F) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    IdentDistrib (fun ω (i : Fin k) => S.Y i.val ω)
      (fun ω (i : Fin k) => S.Y (σ i).val ω) S.P S.P := by
  have hm (i : Fin k) := (h.measurable i.val).aemeasurable (μ := S.P)
  refine ⟨(measurable_pi_iff.mpr (fun i : Fin k => h.measurable i.val)).aemeasurable,
    (measurable_pi_iff.mpr (fun i => h.measurable (σ i).val)).aemeasurable, ?_⟩
  have hi := h.iid.precomp (Fin.val_injective (n := k))
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hi,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => hm (σ i))).mp (hi.precomp σ.injective)]
  congr 1
  funext i
  exact ((S.mark_law i.val).symm.trans (S.mark_law (σ i).val)).map_eq

/-- At fixed count, any one of the marks can be designated as the final
one without changing the expectation of a function of the sum. -/
theorem swap_last (h : PoissonRoot S F) (f : ℝ → ℝ) (hf : Measurable f)
    (n i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
    (∫ ω, S.Y i ω * f (η + ∑ j ∈ Finset.range (n+1), S.Y j ω) ∂S.P) =
      ∫ ω, S.Y n ω * f (η + ∑ j ∈ Finset.range (n+1), S.Y j ω) ∂S.P := by
  let a : Fin (n+1) := ⟨i, Finset.mem_range.mp hi⟩
  let σ := Equiv.swap a (Fin.last n)
  let g := fun z : Fin (n+1) → ℝ => z a * f (η + ∑ j, z j)
  have hg : Measurable g := (measurable_pi_apply a).mul (hf.comp (measurable_const.add
    (Finset.univ.measurable_sum (f := fun j (z : Fin (n+1) → ℝ) => z j)
      (fun j _ => measurable_pi_apply j))))
  have e := ((marks_swap h σ).comp hg).integral_eq
  have hs (ω : S.Ω) :
      (∑ j, S.Y (σ j).val ω) = ∑ j, S.Y (j : Fin (n+1)).val ω :=
    Equiv.sum_comp σ (fun j => S.Y j.val ω)
  have hr (ω : S.Ω) :
      (∑ j, S.Y (j : Fin (n+1)).val ω) = ∑ j ∈ Finset.range (n+1), S.Y j ω :=
    Fin.sum_univ_eq_sum_range (fun j => S.Y j ω) _
  have ha : σ a = Fin.last n := Equiv.swap_apply_left _ _
  simp only [Function.comp_apply, g, hs, hr, ha] at e
  exact e

theorem x_meas (S : Moment.Samples d s η) : Measurable S.X :=
  S.measV.div (measurable_const.add (S.measU.mul S.measV))

theorem product_int (S : Moment.Samples d s η) (hs : 0 < s) (hη : 0 < η)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    {A : S.Ω → ℝ} (hA : Measurable A) :
    Integrable (fun p : S.Ω × S.Ω => S.X p.2 * f (A p.1 + S.X p.2)) (S.P.prod S.P) := by
  have hx : Measurable (fun p : S.Ω × S.Ω => S.X p.2) := (x_meas S).comp measurable_snd
  apply (integrable_const ((1 / η) * C)).mono'
    (hx.mul (hf.comp ((hA.comp measurable_fst).add hx))).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    change ‖S.X p.2 * f (A p.1 + S.X p.2)‖ ≤ 1 / η * C
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.x_nonneg hs p.2)]
    exact mul_le_mul (S.x_bound hs hη _ (S.u_lower _)) (hb _) (abs_nonneg _)
      (by positivity)

/-- The last mark is independent of the preceding sum. Its law can
therefore be realized using the message on a fresh copy of the space. -/
theorem fresh_mark (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, S.Y n ω * f (η + ∑ j ∈ Finset.range (n+1), S.Y j ω) ∂S.P) =
      ∫ ω, ∫ ω', S.X ω' * f (η + (∑ j ∈ Finset.range n, S.Y j ω) + S.X ω')
        ∂S.P ∂S.P := by
  let A := fun ω => η + ∑ j ∈ Finset.range n, S.Y j ω
  have hA : Measurable A := measurable_const.add
    ((Finset.range n).measurable_sum (f := S.Y) (fun i _ => h.measurable i))
  have hi : IndepFun A (S.Y n) S.P := by
    have hi' := h.iid.indepFun_finsetSum_of_notMem h.measurable
      (show n ∉ Finset.range n by simp)
    have he : A = (fun x : ℝ => η + x) ∘ (∑ i ∈ Finset.range n, S.Y i) := by
      ext ω
      simp only [A, Function.comp_apply, Finset.sum_apply]
    rw [he]
    exact hi'.comp (measurable_const.add measurable_id) measurable_id
  have hm : IdentDistrib (fun ω => (A ω, S.Y n ω))
      (Prod.map A S.X) S.P (S.P.prod S.P) := by
    refine ⟨(hA.prodMk (h.measurable n)).aemeasurable,
      (hA.prodMap (x_meas S)).aemeasurable, ?_⟩
    have he : S.P.map (S.Y n) = S.P.map S.X := (S.mark_law n).map_eq.symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable
      (h.measurable n).aemeasurable).mp hi, he, Measure.map_prod_map S.P S.P hA (x_meas S)]
  let g (p : ℝ × ℝ) := p.2 * f (p.1 + p.2)
  have hg : Measurable g := measurable_snd.mul (hf.comp (measurable_fst.add measurable_snd))
  have he := (hm.comp hg).integral_eq
  simp only [Finset.sum_range_succ, ← add_assoc]
  exact he.trans (integral_prod _ (product_int S hs hη f hf hb hA))

/-- Decompose an expectation by the value of the Poisson count. The count
is independent of the entire sequence, so the inner averages are ordinary
expectations of deterministic-length sums. -/
theorem count_mixture (h : PoissonRoot S F) (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun ω => g (S.U ω)) S.P) :
    HasSum (fun n : ℕ => S.P.real {ω | S.N ω = n} *
      ∫ ω, g (η + ∑ i ∈ Finset.range n, S.Y i ω) ∂S.P) (∫ ω, g (S.U ω) ∂S.P) := by
  let A (n : ℕ) := {ω | S.N ω = n}
  have hA (n : ℕ) : MeasurableSet (A n) := S.measN (measurableSet_singleton n)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro n k hne
    exact Set.disjoint_left.mpr fun ω hn hk => hne ((show S.N ω = n from hn).symm.trans hk)
  have hu : (⋃ n, A n) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨S.N ω, rfl⟩
  have hadd := hasSum_integral_iUnion hA hd hi.integrableOn
  rw [hu, setIntegral_univ] at hadd
  apply hadd.congr_fun
  intro n
  let θ : ℕ → ℝ := ({n} : Set ℕ).indicator (fun _ => (1 : ℝ))
  let ψ (z : ℕ → ℝ) := g (η + ∑ i ∈ Finset.range n, z i)
  have hθ : Measurable θ := measurable_const.indicator (measurableSet_singleton n)
  have hψ : Measurable ψ := hg.comp (measurable_const.add
    ((Finset.range n).measurable_sum (f := fun i (z : ℕ → ℝ) => z i)
      (fun i _ => measurable_pi_apply i)))
  have hp := (h.independent.comp hθ hψ).integral_fun_mul_eq_mul_integral
    (hθ.comp S.measN).aestronglyMeasurable
    (hψ.comp (measurable_pi_iff.mpr h.measurable)).aestronglyMeasurable
  have he : ∀ ω, θ (S.N ω) = (A n).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hn : S.N ω = n <;> simp [θ, A, hn]
  simp only [Function.comp_apply, he] at hp
  rw [integral_indicator_const _ (hA n), smul_eq_mul, mul_one] at hp
  refine hp.symm.trans ?_
  rw [← integral_indicator (hA n)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    dsimp only [Function.comp_apply, ψ]
    by_cases he : ω ∈ A n
    · rw [Set.indicator_of_mem he, Set.indicator_of_mem he, one_mul, S.sum_U ω,
        show S.N ω = n from he]
    · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he, zero_mul]

/-- The Poisson probabilities exactly absorb the number of choices of a mark. -/
theorem count_recursion (h : PoissonRoot S F) (n : ℕ) :
    S.P.real {ω | S.N ω = n+1} * ((n+1 : ℕ) : ℝ) =
      d * S.P.real {ω | S.N ω = n} := by
  rw [h.count, h.count, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hc : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Sum over the possible choices of a distinguished mark before averaging over n. -/
theorem fixed_count (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, ((η + ∑ j ∈ Finset.range (n+1), S.Y j ω) - η) *
      f (η + ∑ j ∈ Finset.range (n+1), S.Y j ω) ∂S.P) =
      ((n+1 : ℕ) : ℝ) * ∫ ω, ∫ ω', S.X ω' *
        f (η + (∑ j ∈ Finset.range n, S.Y j ω) + S.X ω') ∂S.P ∂S.P := by
  let A := fun ω => η + ∑ j ∈ Finset.range (n+1), S.Y j ω
  have hA : Measurable A := measurable_const.add
    ((Finset.range (n+1)).measurable_sum (f := S.Y) (fun i _ => h.measurable i))
  have hi (i : ℕ) : Integrable (fun ω => S.Y i ω * f (A ω)) S.P := by
    have hx : Integrable S.X S.P := by
      simpa using S.x_int hs hη (show (0 : ℝ) < 1 by norm_num)
    have hy : Integrable (S.Y i) S.P := (S.mark_law i).integrable_iff.mp hx
    refine (hy.norm.const_mul (max C 0)).mono'
      ((h.measurable i).mul (hf.comp hA)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb _).trans (le_max_left _ _)) (abs_nonneg (S.Y i ω))
  simp_rw [add_sub_cancel_left, Finset.sum_mul]
  rw [integral_finsetSum _ (f := fun i ω => S.Y i ω * f (A ω)) (fun i _ => hi i),
    ← fresh_mark h hs hη f hf hb n]
  have he := Finset.sum_congr (rfl : Finset.range (n+1) = Finset.range (n+1))
    (fun i hi => swap_last h f hf n i hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
  exact he

/-- The size-bias formula for a compound Poisson variable. The function
can have either sign. Select a mark, use exchangeability and independence
to remove it, then cancel the number of choices against the Poisson law. -/
theorem size_bias (h : PoissonRoot S F) (hs : 0 < s) (hη : 0 < η)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, (S.U ω - η) * f (S.U ω) ∂S.P) =
      d * ∫ ω, ∫ ω', S.X ω' * f (S.U ω + S.X ω') ∂S.P ∂S.P := by
  let g (x : ℝ) := (x - η) * f x
  let k (x : ℝ) := ∫ ω', S.X ω' * f (x + S.X ω') ∂S.P
  have hg : Measurable g := (measurable_id.sub measurable_const).mul hf
  have hgi : Integrable (fun ω => g (S.U ω)) S.P := by
    refine (((u_int S hs hη).sub (integrable_const η)).norm.const_mul (max C 0)).mono'
      (hg.comp S.measU).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    change ‖(S.U ω - η) * f (S.U ω)‖ ≤ max C 0 * ‖S.U ω - η‖
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb _).trans (le_max_left _ _)) (abs_nonneg (S.U ω - η))
  have hk : Measurable k := by
    have hx : Measurable (fun p : ℝ × S.Ω => S.X p.2) := (x_meas S).comp measurable_snd
    have hm : Measurable (Function.uncurry (fun x ω => S.X ω * f (x + S.X ω))) :=
      hx.mul (hf.comp (measurable_fst.add hx))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hki : Integrable (fun ω => k (S.U ω)) S.P :=
    (product_int S hs hη f hf hb S.measU).integral_prod_left
  have hl := (hasSum_nat_add_iff' 1).mpr (count_mixture h g hg hgi)
  have hz : S.P.real {ω | S.N ω = 0} *
      (∫ ω, g (η + ∑ i ∈ Finset.range 0, S.Y i ω) ∂S.P) = 0 := by simp [g]
  rw [Finset.sum_range_one, hz, sub_zero] at hl
  apply hl.unique
  apply ((count_mixture h k hk hki).mul_left d).congr_fun
  intro n
  dsimp only [g, k]
  rw [fixed_count h hs hη f hf hb n, ← mul_assoc, count_recursion h n, mul_assoc]

end SpectralEdge.Campbell
