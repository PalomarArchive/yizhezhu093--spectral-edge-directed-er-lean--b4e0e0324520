module

public import NeighborhoodUnique

/-! # Matching the directed Poisson cylinder mass -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Neighborhood
open TreeSpace MeasureTheory Filter Topology

/-- A family consists of the children of one internal vertex on one side. -/
abbrev Family (m : ℕ) (τ : Ω) := ↥(coords m τ)
def size {m : ℕ} {τ : Ω} (j : Family m τ) := τ j.val
abbrev Slot (m : ℕ) (τ : Ω) := Σ j : Family m τ, Fin (size j)

def orders (m : ℕ) (τ : Ω) : ℕ := ∏ j : Family m τ, (size j).factorial

theorem orders_pos (m : ℕ) (τ : Ω) : 0 < orders m τ :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- The finite formula includes the correction for tests in the
intersection of an internal row and an internal column. -/
def mass (d : ℝ) (m : ℕ) (τ : Ω) (n : ℕ) : ℝ :=
  let k := Fintype.card (Slot m τ)
  let l := (ball τ m).card
  ((n-1).descFactorial k : ℝ) * (Bernoulli.prob d n)^k *
    (1-Bernoulli.prob d n)^(2*l*n-(l*l+k)) / (orders m τ : ℝ)

theorem cylinder_prob {d : ℝ} (hd : 0 ≤ d) (m : ℕ) (τ : Ω) :
    (law d).real (cylinder m τ) =
      d^(Fintype.card (Slot m τ)) * Real.exp (-2*d*(ball τ m).card) / (orders m τ : ℝ) := by
  let f (j : Address) := Real.exp (-d) * d^(τ j) / ((τ j).factorial : ℝ)
  have pc (j : Address) :
      (law d ((fun σ : Ω => σ j) ⁻¹' {τ j})).toReal = f j := by
    rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _), coordinate_map,
      ← count_map d false, Measure.map_apply (count_meas false) (measurableSet_singleton _)]
    exact count_law hd false _
  rw [measureReal_def, cylinder_inter,
    (coordinates_independent d).measure_inter_preimage_eq_mul
      (coords m τ) (sets := fun j => {τ j}) (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  simp_rw [pc]
  rw [← Finset.prod_attach (coords m τ) f]
  change (∏ j : Family m τ, Real.exp (-d) * d^(size j) / ((size j).factorial : ℝ)) = _
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul, Finset.card_univ]
  have he : Fintype.card (Family m τ) = (ball τ m).card * 2 := by
    unfold Family coords
    rw [Fintype.card_coe, Finset.card_product]
    simp
  have hf : Fintype.card (Slot m τ) = ∑ j : Family m τ, size j := by
    simp [Slot, Fintype.card_sigma]
  rw [he, hf, orders, Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf

theorem cylinder_pos {d : ℝ} (hd : 1 < d) (m : ℕ) (τ : Ω) :
    0 < (law d).real (cylinder m τ) := by
  have h := zero_lt_one.trans hd
  rw [cylinder_prob h.le]
  have hp := orders_pos m τ
  positivity

theorem mass_limit {d : ℝ} (hd : 0 ≤ d) (m : ℕ) (τ : Ω) :
    Tendsto (mass d m τ) atTop (𝓝 ((law d).real (cylinder m τ))) := by
  rw [cylinder_prob hd]
  let k := Fintype.card (Slot m τ)
  let l := (ball τ m).card
  exact (Pattern.clipped_factor_limit hd (k+1) l (l*l+k)).div_const _

end SpectralEdge.Neighborhood
end
