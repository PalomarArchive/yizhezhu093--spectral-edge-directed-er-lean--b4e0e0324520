module

public import UniqueUnion
public import HeavyDraw

/-!
# Uniform expansion for all exposures containing a large fixed core

The bound is simultaneous in the column sets S. The rows counted here
are tested only on S, so any later square exposure containing C and S
retains all of them. The anchored estimate removes the extra column's
own row and applies even to singleton sets.
-/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real Filter Topology
noncomputable section

variable {n : ℕ} {d q δ κ : ℝ} {C T : Finset (Fin n)}

theorem Setup.square (g : Setup d q δ κ C T) {r : ℕ} (hr : 0 < r) :
    (fixed d q T).real {ω | ¬good C r κ ω} ≤ exp (-δ*r)/(1-exp (-δ)) := by
  have h := g.all_blocks ∅ hr
  simp only [empty_inter,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  intro ω hw
  change ¬good C r κ ω at hw
  unfold good at hw
  push_neg at hw
  obtain ⟨S,h₁,h₂,h₃⟩ := hw
  refine ⟨S.card,h₁,h₂,card_le_univ S |>.trans (Fintype.card_fin n).le,?_⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨S,mem_powerset.mpr (subset_univ S),?_⟩
  simp only [union_empty, if_true]
  have hl : (counted S C S ω).card ≤ (rows C S ω).card :=
    card_le_card inter_subset_left
  exact le_trans (Nat.cast_le.mpr hl) h₃.le

theorem Setup.extra (g : Setup d q δ κ C T) :
    (fixed d q T).real {ω | ¬anchored C T κ ω} ≤
      T.card * (exp (-δ-δ*(q-d))/(1-exp (-δ))) := by
  let F (h : Fin n) := {ω | ∃ k : ℕ,
    1 ≤ k ∧ (k:ℝ) ≤ κ*n ∧ k ≤ n ∧ ω ∈ block C {h} k}
  have hf (h : Fin n) (hh : h ∈ T) :
      (fixed d q T).real (F h) ≤ exp (-δ-δ*(q-d))/(1-exp (-δ)) := by
    have he : ({h} : Finset (Fin n)) ∩ T = {h} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr hh)
    simpa only [F,he,card_singleton,Nat.cast_one,mul_one] using
      g.all_blocks {h} (r := 1) one_pos
  have hi := (measureReal_biUnion_finset_le (μ := fixed d q T) T F).trans (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul] at hi
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hi
  intro ω hw
  change ¬anchored C T κ ω at hw
  unfold anchored at hw
  push_neg at hw
  obtain ⟨h,hh,S,hs,hk,hbad⟩ := hw
  apply Set.mem_iUnion₂.mpr
  refine ⟨h,hh,S.card,card_pos.mpr ⟨h,hs⟩,hk,
    (card_le_univ S).trans (Fintype.card_fin n).le,?_⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨S.erase h,mem_powerset.mpr (subset_univ _),?_⟩
  rw [show S.erase h ∪ {h} = S by rw [union_comm,← insert_eq,insert_erase hs],if_pos rfl]
  have he : counted (S.erase h) C S ω = ∅ := by
    ext i
    simp only [counted,mem_inter,mem_union,mem_sdiff,mem_erase,notMem_empty,iff_false]
    rintro ⟨hi,h'⟩
    have ht := hbad i hi
    subst i
    exact h'.elim (fun h₀ => h₀.1 rfl) (fun h₀ => (mem_sdiff.mp h₀).2 hs)
  change ((counted (S.erase h) C S ω).card:ℝ) ≤ threshold n S.card
  rw [he,card_empty,Nat.cast_zero]
  unfold threshold
  positivity

theorem eventually_setup (m : Margins d δ κ) :
    ∀ᶠ n : ℕ in atTop, ∀ C T : Finset (Fin n), Disjoint C T →
      (1-δ)*n ≤ (C.card:ℝ) → T.card ≤ depth n → Setup d (intensity n) δ κ C T := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hl
  have hd := m.hd
  filter_upwards [eventually_gt_atTop (0:ℕ), hl.eventually (eventually_ge_atTop (d^2)),
    hs.eventually_lt_const (half_pos m.hp)] with n hn hq h₁
  intro C T hct hc ht
  have hp : 0 < (n:ℝ) := by positivity
  change d^2 ≤ log (n:ℝ) at hq
  have hnorm : intensity n ^ 2 = log (n:ℝ) := Real.sq_sqrt ((sq_nonneg _).trans hq)
  have hq' : d ≤ intensity n := Real.le_sqrt_of_sq_le hq
  have hq₁ : intensity n ≤ log (n:ℝ) := by nlinarith
  have hq₂ : log (n:ℝ) < n := by linarith [Real.log_le_sub_one_of_pos hp]
  refine ⟨⟨hd,hq',hq₁.trans_lt hq₂⟩,m,hct,hc,?_⟩
  have ht' : (T.card : ℝ) ≤ log (n:ℝ)^2 :=
    (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  change log (n:ℝ)^3 * exp (-log (n:ℝ)) < δ/2 at h₁
  rw [Real.exp_neg,Real.exp_log hp,← div_eq_mul_inv,div_lt_iff₀ hp] at h₁
  exact (mul_le_mul hq₁ ht' (by positivity) ((sq_nonneg _).trans hq)).trans
    ((show log (n:ℝ) * log (n:ℝ)^2 = log (n:ℝ)^3 by ring).trans_le h₁.le)

theorem expansion (hd : 1 < d) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ C T : Finset (Fin n), Disjoint C T →
        (1-δ)*n ≤ (C.card:ℝ) → T.card ≤ depth n →
        (∀ r : ℕ, 0 < r → (fixed d (intensity n) T).real {ω | ¬good C r κ ω} ≤
          exp (-δ*r)/(1-exp (-δ))) ∧
        (fixed d (intensity n) T).real {ω | ¬anchored C T κ ω} ≤
          T.card * (exp (-δ-δ*(intensity n-d))/(1-exp (-δ))) := by
  obtain ⟨δ,κ,m⟩ := margins_exist hd
  refine ⟨δ,κ,m.hp,m.hk,?_⟩
  filter_upwards [eventually_setup m] with n hn
  intro C T hc hs ht
  have h := hn C T hc hs ht
  exact ⟨fun _ hr => h.square hr,h.extra⟩

end
end SpectralEdge.Unique
