module

public import SingularWalk

/-! ## Sufficient tests for the deterministic walk

Here e is a lower bound for a **squared** projected norm. The
projection is onto q = max(1,r−1) trailing directions, so q ≥ r/2.
For r ≥ 2 a single large singular value suffices in place of both
tests. At r = 1 the column test may be skipped in that case but the
row test is still needed. At r = 0 only the row test is used. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix

variable {n r w : ℕ} {e D : ℝ}

def directions (r : ℕ) := max 1 (r-1)

theorem directions_pos (r : ℕ) : 0 < directions r := by unfold directions; omega

theorem directions_le (hr : 0 < r) : directions r ≤ r := by unfold directions; omega

theorem directions_half (r : ℕ) : r ≤ 2 * directions r := by unfold directions; omega

def colNeeded (M : Mat n n) (r : ℕ) (e : ℝ) :=
  0 < r ∧ singular M (n - directions r) ^ 2 < e

def rowNeeded (M : Mat n n) (r : ℕ) (e : ℝ) :=
  r ≤ 1 ∨ singular M (n - directions r) ^ 2 < e

theorem col_small {M : Mat n n} (hc : colNeeded M r e) :
    singular Mᴴ (n - directions r) ^ 2 < e := by
  rw [← singular_adjoint]
  exact hc.2

theorem row_small {M : Mat n n} (Y : Vec n) (hr : r ≤ n) (he : 0 < e)
    (hc : rowNeeded M r e) : singular (addCol M Y) (n+1 - directions r) ^ 2 < e := by
  by_cases h : r ≤ 1
  · rw [show n+1 - directions r = n by unfold directions; omega,
      singular_zero _ _ le_rfl,zero_pow (by decide : 2 ≠ 0)]
    exact he
  have hq := directions_le (show 0 < r by omega)
  rw [show n+1 - directions r = n - directions r + 1 by omega]
  exact (pow_le_pow_left₀ (singular_nonneg _ _) (interlace_col M Y _).1 2).trans_lt
    (hc.resolve_left h)

def budget (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (w r : ℕ) (D e : ℝ) : Prop :=
  if r = 0 then energy X + singular (addCol M Y) (n-w) ^ 2 ≤ Real.exp D * e
  else max (energy Y) (energy X) + singular M (n-r-w) ^ 2 ≤ Real.exp D * e

def columnTest (M : Mat n n) (Y : Vec n) (r : ℕ) (e : ℝ) :=
  colNeeded M r e → e ≤ energy (projection Mᴴ (n - directions r) *ᵥ Y)

def rowTest (M : Mat n n) (Y : Vec n) (X : Vec (n+1)) (r : ℕ) (e : ℝ) :=
  rowNeeded M r e → e ≤ energy (projection (addCol M Y) (n+1 - directions r) *ᵥ star X)

theorem success_of_tests {M : Mat n n} {Y : Vec n} {X : Vec (n+1)}
    (hrn : r ≤ n) (hb : budget M Y X w r D e) (hc : columnTest M Y r e) (ht : rowTest M Y X r e) :
    success M Y X w r D := by
  unfold budget at hb
  unfold success
  split
  next heq =>
    rw [if_pos heq] at hb
    exact passes.of_projection _ _ (show n ≤ n+1-directions r by unfold directions; omega) hb
      (ht (Or.inl (by omega)))
  next heq =>
    rw [if_neg heq] at hb
    have hr := Nat.pos_of_ne_zero heq
    have hq := directions_le hr
    have hy : energy (star Y) + singular Mᴴ (n-r-w)^2 ≤ Real.exp D * e := by
      rw [energy_star, ← singular_adjoint]
      exact (add_le_add (le_max_left _ _) le_rfl).trans hb
    have hx : energy X + singular (addCol M Y) (n-r-w+1)^2 ≤ Real.exp D * e :=
      (add_le_add (le_max_right _ _) (pow_le_pow_left₀ (singular_nonneg _ _)
        (interlace_col M Y _).1 2)).trans hb
    constructor
    · by_cases hn : colNeeded M r e
      · apply passes.of_projection _ _ (show n-r ≤ n-directions r by omega) hy
        rw [star_star]
        exact hc hn
      apply passes.of_large _ _ (show n-r ≤ n-directions r by omega) hy
      rw [← singular_adjoint]
      exact le_of_not_gt fun he => hn ⟨hr,he⟩
    · by_cases hn : rowNeeded M r e
      · exact passes.of_projection _ _ (show n-r+1 ≤ n+1-directions r by omega) hx (ht hn)
      have hnr : 1 < r := lt_of_not_ge fun h => hn (Or.inl h)
      have hg : e ≤ singular M (n-directions r) ^ 2 :=
        le_of_not_gt fun h => hn (Or.inr h)
      apply passes.of_large _ _ (show n-r+1 ≤ n-directions r by unfold directions; omega) hx
      exact hg.trans (pow_le_pow_left₀ (singular_nonneg _ _) (interlace_col M Y _).2 2)

end SpectralEdge.SingularUpdate
end
