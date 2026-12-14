module

public import SpreadMatrix
public import SVFrobenius

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b : ℝ}

abbrev H (q : ℕ) := EuclideanSpace ℂ (Fin q)
def embed (f : Fin q ↪ Fin n) (P : Mat q q) (i : Fin n) : H q :=
  Function.extend f (fun k => (EuclideanSpace.equiv (Fin q) ℂ).symm (P k)) 0 i

def block (ω : Ω n) (z : ℂ) (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n) :=
  (shifted z ω).submatrix e f

def inds (f : Fin q ↪ Fin n) := univ.map f

theorem mem_inds (i : Fin q) : f i ∈ inds f := mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem embed_at (f : Fin q ↪ Fin n) (P : Mat q q) (i : Fin q) :
    embed f P (f i) = (EuclideanSpace.equiv (Fin q) ℂ).symm (P i) :=
  f.injective.extend_apply _ _ _

theorem off_support (P : Mat q q) (i : Fin n) (hi : i ∉ inds f) :
    embed f P i = 0 := by
  unfold embed
  exact Function.extend_apply' _ _ _ (fun ⟨j,hj⟩ => hi (mem_map.mpr ⟨j,mem_univ _,hj⟩))

theorem norm_row (v : H q) : ‖v‖^2 = energy (fun i => v i) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), energy]
  simp only [Complex.sq_norm]

theorem embedded_sq (f : Fin q ↪ Fin n) (P : Mat q q) (i : Fin q) :
    ‖embed f P (f i)‖^2 = energy (P i) := by rw [embed_at,norm_row]; rfl

end SpectralEdge.Spread
end
