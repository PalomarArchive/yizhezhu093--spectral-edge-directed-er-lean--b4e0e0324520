module

public import TGEliminate
public import TGRows
public import TGDegree

/-! ## Inductive transfer up the matched ball

Depth m+1 has cutoff zero, so there is no equation to check there.
At an internal vertex, `fund` first assembles its two child lists.
`transfer` then uses Schur elimination to propagate the dual estimate.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.TreeGreen
open Neighborhood TreeSpace Finset
open scoped ComplexConjugate

abbrev Values := Word → Bool → ℂ

def cost (a : Values) (η t B : ℝ) (v : Word) :=
  2*charge η t*B*(‖a v false‖^2+‖a v true‖^2)

def total (τ : Ω) (m : ℕ) (a : Values) (η : ℝ) :=
  budget (ball τ (m+1)) (cost a η (step m) (degree m τ))

def amt (τ : Ω) (m : ℕ) (a : Values) (η : ℝ) (v : Word) (b : Bool) :=
  ∑ j ∈ range (τ (v,b)), total τ m a η (v ++ [(b,j)])

def message (τ : Ω) (r η : ℝ) (k : ℕ) (v : Word) := iter r η k (subtree τ v)

def sumAt (τ : Ω) (r η : ℝ) (k : ℕ) (v : Word) (b : Bool) :=
  η + ∑ j ∈ range (τ (v,b)), message τ r η k (v ++ [(b,j)])

def send (τ : Ω) (m : ℕ) (a : Values) (r η : ℝ) (k : ℕ) (v : Word) (l : Letter) :=
  let u := v ++ [l]
  let X := message τ r η k u
  Pays η (step m) (degree m τ) (a v l.1) (a u false)
    (remainder ((k:ℝ)*step m) (step m) (a u false) (a v l.1) X)
    X (total τ m a η u)

variable {m k : ℕ} {τ : Ω} {a : Values} {v : Word} {r η : ℝ} {p z f : ℂ}

lemma step_nonneg (m : ℕ) : 0 ≤ step m := by unfold step; positivity

lemma cost_nn (he : 0 < η) (a : Values) (m : ℕ) (τ : Ω) :
    ∀ v, 0 ≤ cost a η (step m) (degree m τ) v := by
  intro v
  have := charge_nonneg he (step m)
  have := degree_nonneg m τ
  unfold cost
  positivity

theorem cash (he : 0 < η) (a : Values) (hv : v ∈ ball τ m) :
    cost a η (step m) (degree m τ) v + amt τ m a η v false + amt τ m a η v true ≤
      total τ m a η v :=
  split_budget (cost_nn he a m τ) (ball_mono τ (Nat.le_succ m) hv) (fun b => τ (v,b))

theorem sumAt_eq (τ : Ω) (r η : ℝ) (k : ℕ) (v : Word) (b : Bool) :
    sumAt τ r η k v b = branchSum η (iter r η k) b (subtree τ v) := by
  simp only [branchSum, count_subtree, branch_subtree, sumAt, message]

theorem message_eq (τ : Ω) (r η : ℝ) (k : ℕ) (v : Word) :
    message τ r η (k+1) v = Star.msg r (sumAt τ r η k v false) (sumAt τ r η k v true) := by
  rw [message, iter, sumAt_eq, sumAt_eq]

theorem sumAt_lower (hr : 0 < r) (he : 0 < η) (τ : Ω) (k : ℕ) (v : Word) (b : Bool) :
    η ≤ sumAt τ r η k v b := by
  rw [sumAt_eq]
  exact branchSum_lower (fun w => (iter_bounds hr he k w).1) η b _

/-- One step, before inverting the effective two-by-two system. -/
theorem fund (he : 0 < η) (hv : v ∈ ball τ m) (hrow : Rows τ a v η z p f)
    (hc : ∀ b j, j < τ (v,b) → send τ m a r η k v (b,j)) :
    let u := ((k:ℝ)+1)*step m
    let U := sumAt τ r η k v false
    let V := sumAt τ r η k v true
    let K := charge η (step m) * degree m τ
    Test (-Complex.I*(U:ℂ)*((u:ℂ)*a v false) - z*((u:ℂ)*a v true) +
      ((u+step m:ℝ):ℂ)*p - (u:ℂ)*f) U
      (charge η (step m) * ‖p‖^2 + K * ‖a v false‖^2 + amt τ m a η v false) ∧
    Test (-Complex.I*(V:ℂ)*((u:ℂ)*a v true) - conj z*((u:ℂ)*a v false)) V
      (K * ‖a v true‖^2 + amt τ m a η v true) := by
  let u := ((k:ℝ)+1)*step m
  have hh (b : Bool) (j : ℕ) (hj : j < τ (v,b)) :
      let w := v ++ [(b,j)]
      let X := message τ r η k w
      Pays η (step m) (degree m τ) (a v b) (a w false)
        (remainder (u-step m) (step m) (a w false) (a v b) X) X (total τ m a η w) := by
    rw [show u - step m = (k:ℝ)*step m by unfold u; ring]
    exact hc b j hj
  constructor
  · exact side (u := u) he (step_nonneg _) _ (le_degree hv false)
      (fun j => a (v ++ [(false,j)]) false)
      (fun j => message τ r η k (v ++ [(false,j)]))
      (fun j => total τ m a η (v ++ [(false,j)])) (hh false) hrow.first
  · have h := side (u := u) he (step_nonneg _) _ (le_degree hv true)
      (fun j => a (v ++ [(true,j)]) false)
      (fun j => message τ r η k (v ++ [(true,j)]))
      (fun j => total τ m a η (v ++ [(true,j)])) (hh true) hrow.second
    simp only [mul_zero, add_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    exact h

theorem transfer (hr : 0 < r) (he : 0 < η) (hz : ‖z‖ = r) {l : Letter}
    (hv : v++[l] ∈ ball τ m)
    (hrow : Rows τ a (v++[l]) η z (a v l.1) 0)
    (hc : ∀ b j, j < τ (v++[l],b) → send τ m a r η k (v++[l]) (b,j)) :
    send τ m a r η (k+1) v l := by
  obtain ⟨h₁,h₂⟩ := fund he hv hrow hc
  simp only [mul_zero, sub_zero] at h₁
  have h := paid (he.trans_le (sumAt_lower hr he τ k (v++[l]) false))
    (he.trans_le (sumAt_lower hr he τ k (v++[l]) true)) hz h₁ h₂
    (mul_nonneg (charge_nonneg he _) (degree_nonneg _ _))
  intro b hb
  rw [Nat.cast_add, Nat.cast_one, message_eq]
  exact (h b hb).trans (add_le_add_right (cash he a hv) _)

end SpectralEdge.TreeGreen
end
