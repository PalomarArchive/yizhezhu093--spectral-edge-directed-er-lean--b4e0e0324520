module

public import SpreadStart
public import SpreadCutoff
public import SpreadExpansion

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {j : ℕ} {R C U : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

theorem many (v : Fin n → E) (hvU : ∀ i ∉ U, v i = 0)
    (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hb : 0 < b) (hK : 1 ≤ K) (hκ : κ * exp 1 ≤ 1)
    (hbudget : ∑ i, exp (degree ω i) ≤ K*n)
    (hex : Expansion C R U ω j κ) (hj : 0 < j)
    (he : ∑ i ∈ R, ‖action ω z v i‖^2 ≤ n*b^2)
    (t : ℝ) (hs : j ≤ (level (fun i => ‖v i‖) t).card)
    (ht : large n j a K b t) :
    κ*n < ((level (fun i => ‖v i‖) b).card:ℝ) := by
  have h := forced v hvU ha ha' haz hb hex (from_squared _ hb he)
  exact spread ha (by nlinarith [norm_nonneg z]) hK hb hκ
    (fun i => zero_le_one.trans (degree_pos ω i)) hbudget h hj hs ht

theorem bulk (v : Fin n → E) (hvU : ∀ i ∉ U, v i = 0)
    (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hb : 0 < b) (hK : 1 ≤ K) (hκ : κ * exp 1 ≤ 1)
    (hbudget : ∑ i, exp (degree ω i) ≤ K*n)
    (hex : Expansion C R U ω j κ) (hj : 0 < j) (hn : j ≤ n)
    (he : ∑ i ∈ R, ‖action ω z v i‖^2 ≤ n*b^2)
    (hu : ∀ i, ‖v i‖ ≤ 1) (hl : 2*(j:ℝ) ≤ ∑ i, ‖v i‖^2)
    (hcut : b ≤ cutoff a K (n/j)) :
    κ*n < ((level (fun i => ‖v i‖) b).card:ℝ) := by
  have hn₀ := hj.trans_le hn
  refine many v hvU ha ha' haz hb hK hκ hbudget hex hj he ((j:ℝ)/n)
    (start (fun i => norm_nonneg _) hu hl ?_) ?_
  · have h₁ : (j:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hn)
    rw [sq,←mul_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact mul_le_of_le_one_right (by positivity) h₁
  · exact (mul_le_mul_of_nonneg_right hcut (exp_pos _).le).trans (sufficient ha hK hj hn)

end SpectralEdge.Spread
end
