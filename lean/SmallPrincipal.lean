module

public import ProjectedSpread

@[expose] public section

noncomputable section
namespace SpectralEdge.Spread
open Finset Real
variable {n : ℕ} {a K D c k m r L : ℝ}

open Bernoulli Unique SingularUpdate ModelMoment Matrix
variable {p q ℓ j : ℕ} {e : Fin p ↪ Fin n} {f : Fin q ↪ Fin n}
  {R C S T : Finset (Fin n)} {ω : Ω n} {z : ℂ} {κ b B t : ℝ}

def Sep (z : ℂ) (B : ℝ) :=
  ∀ k : ℕ, 0 < k → ∀ ω : Ω k, ∀ v : Fin k → ℂ, ∀ i,
    ‖v i‖ ≤ Real.exp (B*(k:ℝ)^3) * ∑ j, ‖(shifted z ω *ᵥ v) j‖

theorem principal_bound (h : Sep z B) (ω : Ω n) (x : Fin n → ℂ)
    (i : Fin n) (hi : i ∈ S) :
    ‖x i‖ ≤ Real.exp (B*(S.card:ℝ)^3) * ∑ j ∈ S, ‖restricted ω z S x j‖ := by
  let g := S.equivFin.symm
  let e : Fin S.card ↪ Fin n := g.toEmbedding.trans (Function.Embedding.subtype _)
  let W : Ω S.card := fun p => ω (e p.1,e p.2)
  let v := fun j => x (e j)
  have he (j) : e j ∈ S := (g j).property
  have he' : univ.map e = S := by
    ext j
    rw [mem_map]
    refine ⟨fun ⟨l,_,h⟩ => h ▸ he l,fun hj => ⟨g.symm ⟨j,hj⟩,mem_univ _,?_⟩⟩
    exact congrArg Subtype.val (g.apply_symm_apply ⟨j,hj⟩)
  have hs' (g : Fin n → ℂ) : ∑ i ∈ S, g i = ∑ j, g (e j) :=
    (congrArg (fun A => ∑ i ∈ A, g i) he'.symm).trans (sum_map _ _ _)
  have ha (j) : (shifted z W *ᵥ v) j = restricted ω z S x (e j) := by
    rw [restricted,if_pos (he j),hs',shifted,Matrix.sub_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,Matrix.mulVec,dotProduct]
    simp [Bernoulli.matrix,W,v,ite_mul]
  obtain ⟨l,_,rfl⟩ := mem_map.mp (show i ∈ univ.map e by rw [he']; exact hi)
  have hl := h S.card (card_pos.mpr ⟨_,hi⟩) W v l
  simp_rw [ha] at hl
  have hs (g : Fin n → ℝ) : ∑ i ∈ S, g i = ∑ j, g (e j) :=
    (congrArg (fun A => ∑ i ∈ A, g i) he'.symm).trans (sum_map _ _ _)
  rw [hs]
  exact hl

end SpectralEdge.Spread
end
