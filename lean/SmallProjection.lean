module

public import SmallBall
public import SVExposure

/-! # Anti-concentration for new rows and columns -/

@[expose] public section

namespace SpectralEdge.SmallBall
open MeasureTheory Finset Matrix SingularUpdate Bernoulli
noncomputable section

variable {m n r : ℕ} {p b : ℝ}

/-- Offsets can include all entries already fixed outside the core. -/
def fresh (e : Fin m ↪ Fin n) (I : Finset (Fin n)) (z : Vec m) (ω : Fin n → Bool) : Vec m :=
  fun i => z i + (if e i ∈ I ∧ ω (e i) then 1 else 0)

private def pushed (e : Fin m ↪ Fin n) (P : Mat m m) (k : Fin n) (j : Fin m) : ℂ :=
  ∑ a, if e a = k then P j a else 0

private theorem push (e : Fin m ↪ Fin n) (I : Finset (Fin n)) (z : Vec m)
    (P : Mat m m) (ω : Fin n → Bool) (j : Fin m) :
    (P *ᵥ fresh e I z ω) j = (P *ᵥ z) j +
      ∑ i ∈ I, if ω i then pushed e P i j else 0 := by
  rw [← sum_filter (fun i => ω i = true) (fun i => pushed e P i j)]
  unfold pushed
  rw [sum_comm]
  simp only [sum_ite_eq,mem_filter,mulVec,dotProduct,fresh,mul_add,sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  split <;> simp

private theorem push_col (e : Fin m ↪ Fin n) (P : Mat m m) (i : Fin m) :
    pushed e P (e i) = fun j => P j i := by
  funext j
  simp [pushed,e.injective.eq_iff]

theorem fresh_star (e : Fin m ↪ Fin n) (I : Finset (Fin n)) (z : Vec m)
    (ω : Fin n → Bool) : star (fresh e I z ω) = fresh e I (star z) ω := by
  funext j
  simp [fresh,apply_ite star]


theorem project_col (M : Mat r m) (ℓ : ℕ) (e : Fin m ↪ Fin n) (I : Finset (Fin n))
    (z : Vec m) (J : Finset (Fin m)) (hJ : J.Nonempty) (hJI : ∀ i ∈ J, e i ∈ I)
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2) (hv : ∀ i ∈ J, b^2 ≤ energy (projection M ℓ i)) :
    (bits (Fin n) p).real
      {ω | energy (projection M ℓ *ᵥ fresh e I z ω) ≤ (b/1000)^2} ≤
      2000 / Real.sqrt (J.card * p) := by
  have hsub : J.map e ⊆ I := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact hJI i hi
  have hlarge : ∀ k ∈ J.map e, b^2 ≤ ∑ j, Complex.normSq (pushed e (projection M ℓ) k j) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    rw [push_col]
    exact (hv _ hi).trans_eq (projection_col_energy M ℓ i).symm
  have h := bound (pushed e (projection M ℓ)) (projection M ℓ *ᵥ z)
    (J.map e) I hJ.map hsub hb hp hp' hlarge
  rw [card_map] at h
  simp only [energy,push]
  exact h

theorem project_row (M : Mat r m) (ℓ : ℕ) (e : Fin m ↪ Fin n) (I : Finset (Fin n))
    (z : Vec m) (J : Finset (Fin m)) (hJ : J.Nonempty) (hJI : ∀ i ∈ J, e i ∈ I)
    (hb : 0 < b) (hp : 0 < p) (hp' : p ≤ 1/2) (hv : ∀ i ∈ J, b^2 ≤ energy (projection M ℓ i)) :
    (bits (Fin n) p).real
      {ω | energy (projection M ℓ *ᵥ star (fresh e I z ω)) ≤ (b/1000)^2} ≤
      2000 / Real.sqrt (J.card * p) := by
  simp_rw [fresh_star]
  exact project_col M ℓ e I _ J hJ hJI hb hp hp' hv

end
end SpectralEdge.SmallBall
