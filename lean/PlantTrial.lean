module

public import PlantStream

/-! # Conditional tests at one extension -/

@[expose] public section

namespace SpectralEdge.Plant
open MeasureTheory Finset Matrix SingularUpdate Bernoulli
noncomputable section

variable {n k m r : ℕ} {κ b d : ℝ}

def Controlled (μ : Measure (Fin n → Bool)) (d : ℝ) : Prop :=
  ∀ E, μ.real E ≤ 2 * (baseline d n).real E

def colFailure (M : Mat k k) (Y : Vec k) (j : ℕ) (e : Fin k ↪ Fin n)
    (I : Finset (Fin n)) (κ b : ℝ) : Prop :=
  spreadCol M j e I κ b ∧ ¬columnTest M Y j ((b/1000)^2)

def rowFailure (M : Mat k k) (Y : Vec k) (X : Vec (k+1)) (j : ℕ) (e : Fin (k+1) ↪ Fin n)
    (I : Finset (Fin n)) (κ b : ℝ) : Prop :=
  spreadRow M Y j e I κ b ∧ ¬rowTest M Y X j ((b/1000)^2)

private theorem chance (M : Mat r m) (ℓ : ℕ) (e : Fin m ↪ Fin n)
    (I : Finset (Fin n)) (z : Vec m)
    (hκ : 0 < κ) (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ (n:ℝ)/2)
    (hsp : SpreadProjection M ℓ e I κ b) {μ : Measure (Fin n → Bool)}
    (hc : Controlled μ d) :
    μ.real {ω | energy (projection M ℓ *ᵥ SmallBall.fresh e I z ω) ≤ (b/1000)^2} ≤
      4000 / Real.sqrt (κ*d) := by
  obtain ⟨J,hJ,hI,hv⟩ := hsp
  have hn : 0 < (n:ℝ) := by linarith
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hκ hn).trans_le hJ))
  have hp := div_pos hd hn
  have hp' : d / n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have he : baseline d n = SmallBall.bits (Fin n) (d/n) := by
    have h1 := prob_eq hd.le (show d ≤ n by linarith) (by exact_mod_cast hn)
    have h2 : prob (d / n) 1 = d/n := by
      rw [prob_eq hp.le (by norm_num; linarith) (by decide)]
      simp
    simp only [baseline,SmallBall.bits,bit,h1,h2]
  apply (hc _).trans
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (SmallBall.project_col M ℓ e I z J hj hI hb hp hp' hv) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,show (2:ℝ)*2000 = 4000 by norm_num]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply Real.sqrt_le_sqrt
  rw [← show κ * (n:ℝ) * (d/n) = κ*d by field_simp]
  exact mul_le_mul_of_nonneg_right hJ hp.le

theorem chance_col (M : Mat k k) (j : ℕ) (e : Fin k ↪ Fin n)
    (I : Finset (Fin n)) (z : Vec k) (hκ : 0 < κ) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ (n:ℝ)/2) {μ : Measure (Fin n → Bool)} [IsProbabilityMeasure μ]
    (hc : Controlled μ d) :
    μ.real {ω | colFailure M (SmallBall.fresh e I z ω) j e I κ b} ≤
      4000 / Real.sqrt (κ*d) := by
  by_cases hsp : SpreadProjection Mᴴ (k - directions j) e I κ b
  · apply le_trans _ (chance Mᴴ _ e I z hκ hb hd hd' hsp hc)
    refine measureReal_mono ?_
    intro ω hω
    exact le_of_not_gt (fun hh => hω.2 (fun _ => hh.le))
  have h : {ω | colFailure M (SmallBall.fresh e I z ω) j e I κ b} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hω => hω.2 (fun h => (hsp (hω.1 h)).elim)
  rw [h,measureReal_empty]
  positivity

theorem chance_row (M : Mat k k) (Y : Vec k) (j : ℕ) (e : Fin (k+1) ↪ Fin n)
    (I : Finset (Fin n)) (z : Vec (k+1)) (hκ : 0 < κ) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ (n:ℝ)/2) {μ : Measure (Fin n → Bool)} [IsProbabilityMeasure μ]
    (hc : Controlled μ d) :
    μ.real {ω | rowFailure M Y (SmallBall.fresh e I z ω) j e I κ b} ≤
      4000 / Real.sqrt (κ*d) := by
  by_cases hsp : SpreadProjection (addCol M Y) (k+1 - directions j) e I κ b
  · apply le_trans _ (chance (addCol M Y) _ e I (star z) hκ hb hd hd' hsp hc)
    refine measureReal_mono ?_
    intro ω hω
    exact le_of_not_gt (fun hh => hω.2 (fun _ => by rw [SmallBall.fresh_star]; exact hh.le))
  have h : {ω | rowFailure M Y (SmallBall.fresh e I z ω) j e I κ b} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hω => hω.2 (fun h => (hsp (hω.1 h)).elim)
  rw [h,measureReal_empty]
  positivity

end
end SpectralEdge.Plant
