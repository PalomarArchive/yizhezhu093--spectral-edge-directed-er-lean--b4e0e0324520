module

public import TGRec

/-!
# The matched-neighborhood estimate

Compare one finite Hermitized resolvent entry with the finite PGW
iteration. The tree need only agree through the edges incident to
depths 0,...,m. The graph beyond this region is entirely unrestricted.
The discrepancy is at most 2 √B / (η² (m+1)), where B is the largest
of the two child counts in the internal ball. Thus even a linear
degree bound suffices. See `err_limit` for the almost-sure limit.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.TreeGreen
open Neighborhood TreeSpace Finset BlockGreen CouplingLimit

variable {n m : ℕ} {ω : Bernoulli.Ω n} {τ : Ω} {ℓ : Word → Fin n}
  {i : Fin n} {η r : ℝ} {w : ℂ} {v : Word} {l : Letter} {a : Values}

theorem propagate (hr : 0 < r) (he : 0 < η) (hw : ‖w‖ = 1) (h : Match m i ω τ ℓ)
    (k : ℕ) (hk : v.length + k = m) (hv : v++[l] ∈ ball τ (m+1)) :
    send τ m (coord ℓ (column ω i η (r*w))) r η k v l := by
  let a := coord ℓ (column ω i η (r*w))
  induction k generalizing v l with
  | zero =>
    intro b hb
    simp only [message, iter, remainder, Nat.cast_zero, zero_mul,
      Complex.ofReal_zero, zero_add]
    have hh := leaf he (step_nonneg m) (degree_nonneg m τ) (a v l.1) (a (v++[l]) false)
      (a (v++[l]) true) b hb
    exact hh.trans (add_le_add_right (pay_here (cost_nn he a m τ) hv) _)
  | succ k ih =>
    have hv' := earlier hv (by simp; omega)
    have hz : ‖phase (r*w) (active (v++[l]))‖ = r := by
      cases hv : active (v++[l]) <;>
        simp [phase, norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply transfer hr he hz hv' (rows_child h he (r*w) hv')
    intro b j hj
    exact ih (by simp; omega) (mem_snoc.mpr ⟨hv',hj⟩)

theorem root_bound (hr : 0 < r) (he : 0 < η) (hw : ‖w‖ = 1)
    (hrow : Rows τ a [] η (r*w) 0 1)
    (hc : ∀ b j, j < τ ([],b) → send τ m a r η m [] (b,j)) :
    η * |-(w*a [] true).re - finitePair r η m τ|^2 ≤ total τ m a η [] := by
  obtain ⟨h₁,h₂⟩ := fund he (nil_mem τ m) hrow hc
  have htt : ((m:ℝ)+1)*step m = 1 := by
    unfold step
    field_simp
  simp only [htt, Complex.ofReal_one, one_mul, mul_zero, add_zero, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add] at h₁ h₂
  have hh := root he hr (he.trans_le (sumAt_lower hr he τ m [] false))
    (sumAt_lower hr he τ m [] true) hw h₁ h₂
  have hs : finitePair r η m τ =
      Star.pair r (sumAt τ r η m [] false) (sumAt τ r η m [] true) / r := by
    rw [finitePair, sumAt_eq, sumAt_eq, subtree_nil]
  rw [hs]
  apply hh.trans
  apply le_trans _ (cash he a (nil_mem τ m))
  have hu := cost_nn he a m τ []
  unfold cost at hu ⊢
  linarith only [hu]

/-- Deterministic estimate for precisely the event used in the
finite pattern calculation; no approximation of Green entries,
control of the rest of the graph, or bound on its size is assumed. -/
theorem match_bound (hr : 0 < r) (he : 0 < η) (hw : ‖w‖ = 1)
    (h : Match m i ω τ ℓ) :
    |paired (Bernoulli.matrix ω) w η r i - finitePair r η m τ| ≤ err η m τ := by
  let a := coord ℓ (column ω i η (r*w))
  have hh := root_bound (m := m) hr he hw (rows_root h he (r*w))
    (fun b j hj => propagate hr he hw h m (v := []) (l := (b,j)) (Nat.zero_add _)
      (mem_snoc.mpr ⟨nil_mem _ _,hj⟩))
  have hp : paired (Bernoulli.matrix ω) w η r i = -(w*a [] true).re := by
    simp only [a, coord, h.root, which, active_nil, copyAt, column, paired]
    rfl
  have hle : total τ m a η [] ≤ 2*charge η (step m)*degree m τ*(1/η^2) := by
    unfold total
    rw [budget_root]
    unfold cost
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (energy_le h he (r*w))
      (mul_nonneg (mul_nonneg (by norm_num) (charge_nonneg he _)) (degree_nonneg _ _))
  rw [hp]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ he, mul_comm]
  exact hh.trans hle

end SpectralEdge.TreeGreen
end
