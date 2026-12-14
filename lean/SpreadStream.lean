module

public import SmallSeed
public import SpreadExpansion

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

variable {M : Mat p q}

open Matrix
variable {σ : Equiv.Perm (Fin n)} {T : Finset (Fin n)} {B : ℝ}

theorem shifted_star (ω : Ω n) (z : ℂ) (i j : Fin n) :
    shifted (star z) ω i j = star (shifted z ω i j) := by
  simp [shifted,Bernoulli.matrix,Matrix.one_apply,apply_ite star]

theorem sep_star (hs : Sep z B) : Sep (star z) B := by
  intro k hk ω v i
  have he (j : Fin k) : (shifted (star z) ω *ᵥ v) j =
      star ((shifted z ω *ᵥ (star v)) j) := by
    simp only [mulVec,dotProduct,shifted_star,star_sum,StarMul.star_mul,Pi.star_apply,
      star_star,mul_comm]
  simp_rw [he,norm_star]
  simpa only [Pi.star_apply,norm_star] using hs k hk ω (star v) i

theorem stream_adjoint (h : p ≤ n) :
    (Plant.block σ p (shifted z ω))ᴴ =
      block (Unique.trans ω) (star z) (Plant.embed σ p h) (Plant.embed σ p h) := by
  ext i j
  rw [conjTranspose_apply,Plant.block_apply σ h,block,submatrix_apply,shifted_star]
  by_cases hij : i = j
  · subst j; rfl
  by_cases hω : ω (Plant.embed σ p h j, Plant.embed σ p h i) = true <;>
    simp [Unique.trans, shifted, Bernoulli.matrix, Matrix.one_apply, hij, Ne.symm hij, hω]

theorem stream_rect (h : p+1 ≤ n) :
    addCol (Plant.block σ p (shifted z ω)) (column (Plant.block σ (p+1) (shifted z ω))) =
      block ω z (Plant.embed σ p (by omega)) (Plant.embed σ (p+1) h) := by
  ext i j
  cases j using Fin.cases with
  | zero => simp only [addCol_zero,column,Plant.block_apply σ h,Plant.embed_succ,block,
      submatrix_apply]
  | succ j => simp only [addCol_succ,Plant.block_apply σ (show p ≤ n by omega),
      Plant.embed_succ,block,submatrix_apply]

theorem stream_inds (h : p+1 ≤ n) :
    inds (Plant.embed σ (p+1) h) = insert (Plant.embed σ (p+1) h 0)
      (inds (Plant.embed σ p (by omega))) := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    cases j using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ j =>
      rw [Plant.embed_succ]
      exact mem_insert_of_mem (mem_inds j)
  intro i hi
  rcases mem_insert.mp hi with rfl|h₁
  · exact mem_inds _
  obtain ⟨j,_,rfl⟩ := mem_map.mp h₁
  rw [← Plant.embed_succ σ h j]
  exact mem_inds _

end SpectralEdge.Spread
end
