module

public import DegreeMoments

/-! # Concentration for independent nonidentical row scores -/

@[expose] public section

namespace SpectralEdge.Unique
open Heavy Bernoulli Finset MeasureTheory Real
noncomputable section

variable {n : ℕ} {d q : ℝ} {T : Finset (Fin n)}

def rowSum (f : Fin n → Row n → ℝ) (ω : Ω n) :=
  ∑ i, f i (fun j => ω (i,j))

theorem row_var (d q : ℝ) (T : Finset (Fin n)) (f : Fin n → Row n → ℝ)
    {B : ℝ} (hb : ∀ i, (∫ ω, (f i (fun j => ω (i,j)))^2 ∂fixed d q T) ≤ B) :
    (∫ ω, (rowSum f ω - (∫ σ, rowSum f σ ∂fixed d q T))^2 ∂fixed d q T) ≤ n*B := by
  let P := fixed d q T
  let m (i : Fin n) := ∫ σ, f i (fun j => σ (i,j)) ∂P
  let g (i : Fin n) (s : Row n) := f i s - m i
  let y (i : Fin n) (ω : Ω n) := g i (fun j => ω (i,j))
  have he (ω : Ω n) : rowSum f ω - (∫ σ, rowSum f σ ∂P) = ∑ i, y i ω := by
    unfold rowSum y g m
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),sum_sub_distrib]
  have hz (i : Fin n) : (∫ ω, y i ω ∂P) = 0 := by
    unfold y g m
    rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
      probReal_univ,one_smul,sub_self]
  have hi (i : Fin n) : (∫ ω, ∑ j, y i ω * y j ω ∂P) ≤ B := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),sum_eq_single i]
    · unfold y g
      simp_rw [← sq,sub_sq]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
        probReal_univ,one_smul,integral_mul_const,integral_const_mul]
      have hm : (∫ ω, f i (fun j => ω (i,j)) ∂P) = m i := rfl
      rw [hm]
      have hb' : (∫ ω, (f i (fun j => ω (i,j)))^2 ∂P) ≤ B := hb i
      linarith only [hb',sq_nonneg (m i)]
    · intro j _ hj
      exact (row_independent d q T (Ne.symm hj) (g i) (g j)).trans (by
        change (∫ ω, y i ω ∂P) * _ = 0
        rw [hz,zero_mul])
    · simp
  change (∫ ω, (rowSum f ω - (∫ σ, rowSum f σ ∂P))^2 ∂P) ≤ _
  simp_rw [he,sq,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact (sum_le_sum (fun i _ => hi i)).trans_eq (by rw [sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul])

theorem row_cheb (d q : ℝ) (T : Finset (Fin n)) (f : Fin n → Row n → ℝ)
    {B : ℝ} (hb : ∀ i, (∫ ω, (f i (fun j => ω (i,j)))^2 ∂fixed d q T) ≤ B)
    {t : ℝ} (ht : 0 < t) :
    (fixed d q T).real {ω | t ≤ |rowSum f ω - (∫ σ, rowSum f σ ∂fixed d q T)|} ≤ n*B/t^2 := by
  let P := fixed d q T
  let Y := fun ω => rowSum f ω - (∫ σ, rowSum f σ ∂P)
  have hp : 0 ≤ᵐ[P] (fun ω => (Y ω)^2) := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have h := (mul_meas_ge_le_integral_of_nonneg hp Integrable.of_finite (t^2)).trans
    (row_var d q T f hb)
  rw [div_eq_mul_inv,← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos ht),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (sq_nonneg _)) h
  intro ω hω
  exact (pow_le_pow_left₀ ht.le (show t ≤ |Y ω| from hω) 2).trans_eq (sq_abs _)

end
end SpectralEdge.Unique
