module

public import PlantCount
public import UniqueDegree
public import BottomScale

/-! # The core, the candidate set, and a deterministic exposure length -/

@[expose] public section

namespace SpectralEdge.Plant
open Bernoulli MeasureTheory Filter Topology Real Finset Bottom
noncomputable section

private theorem room {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (finish n:ℝ) ≤ c*n ∧ 2 ≤ c*n ∧
      c*n/2 ≤ (⌊c*n⌋₊:ℝ) ∧ (⌊c*n⌋₊:ℝ) ≤ c*n := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [Unique.depth_sqrt,ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (1/c))] with n hh h₂ h₁
  change (finish n:ℝ) ≤ Real.sqrt n at hh
  change 2 ≤ c*n at h₂
  change 1/c ≤ c*n at h₁
  refine ⟨hh.trans ?_,h₂,?_,Nat.floor_le (by positivity)⟩
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₁)
        (Nat.cast_nonneg (α := ℝ) n)]⟩
  · linarith only [h₂,Nat.lt_floor_add_one (c*n)]

theorem selection {δ κ ε : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (he : 0 < ε) (D : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ err : ℕ → ℝ, (∀ n, 0 ≤ err n) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n), T.card = finish n →
        ∃ V I : Finset (Fin n), ∃ N : ℕ, Disjoint V T ∧ Disjoint I (V ∪ T) ∧
          (1-δ)*n ≤ (I.card:ℝ) ∧ (n:ℝ)-I.card ≤ κ/2*n ∧
          (N:ℝ) ≤ chance D ^ 2 * V.card / 2 ∧
          exp (-(chance D)^2 * V.card / 10) ≤ err n ∧
          pause n ≤ N ∧ γ*n ≤ (↑(N/8 : ℕ) : ℝ) ∧ (N:ℝ) ≤ ε^2*n ∧
          8*(N+finish n) ≤ n := by
  let θ := min (1/16) (min (δ/2) (κ/4))
  have ht : 0 < θ := by unfold θ; positivity
  have ht₀ : θ ≤ 1/16 := min_le_left _ _
  have ht₁ : θ ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : θ ≤ κ/4 := (min_le_right _ _).trans (min_le_right _ _)
  let s := min (ε^2/8) ((chance D)^2 * θ / 32)
  have hp := chance_pos D
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ ε^2 / 8 := min_le_left _ _
  have hs₂ : s ≤ (chance D)^2 * θ / 32 := min_le_right _ _
  let c := (chance D)^2 * θ / 20
  have hc : 0 < c := by unfold c; positivity
  refine ⟨s/2,half_pos hs,fun n => exp (-(c*n)),fun _ => (exp_pos _).le,?_,?_⟩
  · exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc))
  filter_upwards [room ht,room hs,finish_room] with n ⟨hf,_,hv,hv'⟩ ⟨hf',_,hu,hu'⟩ hw
  intro T hT
  let m := ⌊θ*n⌋₊
  let l := ⌊s*n⌋₊
  let N := 8*l
  have hm : 8*(m + finish n) ≤ n := by
    have hn : 8*((m:ℝ)+finish n) ≤ (n:ℝ) :=
      by linarith only [hv',hf,mul_le_mul_of_nonneg_right ht₀ (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hn
  have htop : m ≤ (Tᶜ).card := by
    rw [card_compl,Fintype.card_fin,hT]
    omega
  obtain ⟨V,hV,hcV⟩ := exists_subset_card_eq htop
  have hd : Disjoint V T := disjoint_left.mpr fun i hi => mem_compl.mp (hV hi)
  let I := (V ∪ T)ᶜ
  have hi : (I.card:ℝ) + V.card + finish n = (n:ℝ) := by
    have hi' : I.card + V.card + finish n = n := by
      unfold I
      rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,hT,hcV]
      omega
    exact_mod_cast hi'
  have hl : (V.card:ℝ) ≤ θ*n := by rw [hcV]; exact hv'
  have huV : θ*n/2 ≤ (V.card:ℝ) := by rw [hcV]; exact hv
  have heN : (N:ℝ) = 8*(l:ℝ) := by simp [N]
  have hNs : (N:ℝ) ≤ (chance D)^2 * V.card / 2 := by
    rw [heN]
    linarith only [hu',mul_le_mul_of_nonneg_right hs₂ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left huV (sq_nonneg (chance D))]
  have hNm : N ≤ m := by
    have hh : (chance D)^2 ≤ 1 := by nlinarith only [hp,chance_lt D]
    have hle : (N:ℝ) ≤ (V.card:ℝ) := by
      linarith only [hNs,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) V.card),
        Nat.cast_nonneg (α := ℝ) V.card]
    exact (Nat.cast_le.mp hle).trans_eq hcV
  refine ⟨V,I,N,hd,disjoint_compl_left,?_,?_,hNs,?_,?_,?_,?_,by omega⟩
  · linarith only [hi,hl,hf,mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [hi,hl,hf,mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg (α := ℝ) n)]
  · apply Real.exp_le_exp.mpr
    unfold c
    linarith only [mul_le_mul_of_nonneg_left huV (sq_nonneg (chance D))]
  · have h : finish n ≤ N := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [heN]
      linarith only [hf',hu,Nat.cast_nonneg (α := ℝ) l]
    omega
  · rw [show N/8 = l by omega]
    linarith only [hu]
  · rw [heN]
    linarith only [hu',mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg (α := ℝ) n)]

end
end SpectralEdge.Plant
