module

public import Bridge
public import Mathlib.Topology.Order.Monotone

/-! ## Eliminating the compactified-law extraction hypothesis
Work with Laplace transforms on positive real arguments. A single
ultrafilter gives simultaneous limits at every fixed argument, without
requiring convergence of the trees, a tightness postulate, or a Skorokhod
representation. The auxiliary profile is not a probability measure. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Profile
open Filter Topology Real MeasureTheory Cavity

variable {d s : ℝ} {η F : ℕ → ℝ}

def poisson (d x : ℝ) := 1 - exp (-(d*x))

lemma poisson_cont (d : ℝ) : Continuous (poisson d) := by
  unfold poisson
  fun_prop

structure Shape (d : ℝ) where
  u : ℝ → ℝ
  mono : Monotone u
  nn : ∀ t, 0 ≤ u t
  bound : ∀ t, u t ≤ 1
  a : ℝ
  b : ℝ
  low : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 a)
  high : Tendsto u atTop (𝓝 b)

def Shape.y (S : Shape d) (t : ℝ) := poisson d (S.u t)

structure Along (L : ∀ n, Law d s (η n) (F n)) (p : Filter ℕ) (S : Shape d) : Prop where
  u : ∀ t, 0 < t → Tendsto (fun n => (L n).u t) p (𝓝 (S.u t))
  y : ∀ t, 0 < t → Tendsto (fun n => (L n).y t) p (𝓝 (S.y t))

theorem shape_exists (L : ∀ n, Law d s (η n) (F n)) (hs : 0 < s)
    (he : Tendsto η atTop (𝓝 0)) :
    ∃ (p : Filter ℕ) (_ : p.NeBot) (S : Shape d), p ≤ atTop ∧ Along L p S := by
  obtain ⟨P, hP⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let p : Filter ℕ := P
  haveI : p.NeBot := by unfold p; infer_instance
  let g (t : ℝ) (n : ℕ) := if 0 < t then (L n).u t else 0
  have hg (t : ℝ) (n : ℕ) : g t n ∈ Set.Icc (0:ℝ) 1 := by
    unfold g
    split_ifs with ht
    · refine ⟨(L n).u_nonneg hs ht, ?_⟩
      have hi := integral_mono ((L n).intX hs ht)
        (integrable_const (μ := (L n).P) (1:ℝ)) (fun _ => cap_le_one _ _)
      rw [integral_const, probReal_univ, one_smul] at hi
      exact hi
    · exact ⟨le_rfl, zero_le_one⟩
  have hex (t : ℝ) : ∃ x ∈ Set.Icc (0:ℝ) 1, Tendsto (g t) p (𝓝 x) := by
    have h := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (0:ℝ) 1)
      (P.map (g t)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        exact Filter.mem_of_superset Filter.univ_mem (fun n _ => hg t n))
    rcases h with ⟨x, hx, hlim⟩
    exact ⟨x, hx, hlim⟩
  choose f hf hlim using hex
  have mon : Monotone f := by
    intro a b h
    refine le_of_tendsto_of_tendsto (hlim a) (hlim b) (Eventually.of_forall fun n => ?_)
    by_cases ha : 0 < a
    · have hb := ha.trans_le h
      simp only [g, if_pos ha, if_pos hb]
      refine integral_mono ((L n).intX hs ha) ((L n).intX hs hb) (fun ω => ?_)
      exact sub_le_sub_left (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right h ((L n).X_nonneg hs ω)))) 1
    · rw [show g a n = 0 by simp [g, ha]]
      exact (hg b n).1
  have bb : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨t,rfl⟩; exact (hf t).2⟩
  let S : Shape d := ⟨f, mon, fun t => (hf t).1, fun t => (hf t).2, _, _,
    mon.tendsto_nhdsGT 0, tendsto_atTop_ciSup mon bb⟩
  have hu (t : ℝ) (ht : 0 < t) : Tendsto (fun n => (L n).u t) p (𝓝 (S.u t)) := by
    simpa only [g, if_pos ht] using hlim t
  refine ⟨p, inferInstance, S, hP, hu, ?_⟩
  intro t ht
  have hk := (((he.mono_left hP).const_mul t).add ((hu t ht).const_mul d)).neg.rexp
  have hz := hk.const_sub (1:ℝ)
  simp only [mul_zero, zero_add] at hz
  simp_rw [Law.laplace_eq _ ht]
  exact hz

namespace Shape

variable (S : Shape d)

theorem a_nonneg : 0 ≤ S.a :=
  ge_of_tendsto S.low (Eventually.of_forall S.nn)

theorem lower {t : ℝ} (ht : 0 < t) : S.a ≤ S.u t := by
  apply le_of_tendsto S.low
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with a ha
  exact S.mono (le_of_lt ha)

theorem upper (t : ℝ) : S.u t ≤ S.b := by
  apply ge_of_tendsto S.high
  filter_upwards [eventually_ge_atTop t] with a ha
  exact S.mono ha

theorem a_le_b : S.a ≤ S.b := (S.lower one_pos).trans (S.upper _)

theorem y_zero : Tendsto S.y (𝓝[>] (0 : ℝ)) (𝓝 (poisson d S.a)) :=
  (poisson_cont d).continuousAt.tendsto.comp S.low

theorem y_infty : Tendsto S.y atTop (𝓝 (poisson d S.b)) :=
  (poisson_cont d).continuousAt.tendsto.comp S.high

end Shape
end SpectralEdge.Profile
end
