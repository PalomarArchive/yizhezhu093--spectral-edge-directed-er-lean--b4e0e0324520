module

public import PlantProcess
public import SVCharge

/-! # Deterministic cost of the planted walk -/

@[expose] public section

namespace SpectralEdge.Plant.Plan
open MeasureTheory Finset Matrix SingularUpdate Bernoulli
noncomputable section
open scoped Classical

variable {n w : ℕ} {B K ε : ℝ}

def overhead (B ε : ℝ) := Real.log (1000000 * (B/ε + 4*B))

theorem overhead_nonneg (hB : 1 ≤ B) (hε : 0 < ε) : 0 ≤ overhead B ε := by
  have hh : 0 ≤ B/ε := div_nonneg (by linarith) hε.le
  exact Real.log_nonneg (by linarith)

def payment (n N : ℕ) (B K ε : ℝ) (t j : ℕ) :=
  if t < N then overhead B ε + (2*K)*Real.sqrt ((n:ℝ)/j)
  else (overhead B ε + 2*K)*Real.sqrt n

private theorem payment_spec (hB : 1 ≤ B) (hε : 0 < ε) (hn : 1 ≤ n)
    (N t j : ℕ) (K : ℝ) :
    B/ε + 4*B ≤ Real.exp (payment n N B K ε t j) * (threshold n N K t j / 1000)^2 := by
  have hb : 0 < B := by linarith
  have h (x : ℝ) : B/ε + 4*B = Real.exp (overhead B ε + (2*K)*x) *
      (Real.exp (-K*x) / 1000)^2 := by
    rw [div_pow,← Real.exp_nat_mul,← mul_div_assoc,← Real.exp_add]
    rw [show overhead B ε + 2*K*x + (↑(2:ℕ):ℝ)*(-K*x) = overhead B ε by push_cast; ring]
    rw [overhead,Real.exp_log (by positivity)]
    ring
  rw [threshold,payment]
  split
  · exact (h _).le
  rw [h (Real.sqrt n)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  linarith only [mul_le_mul_of_nonneg_left hs (overhead_nonneg hB hε)]

variable (P : Plan n) (x : Grid n)

def full := ModelMoment.shifted P.z (merge P.I P.A P.base x)

theorem M_sub {t : ℕ} (ht : P.m+t+1 ≤ n) :
    (P.M x (t+1)).submatrix Fin.succ Fin.succ = P.M x t :=
  block_succ P.σ ht _

theorem M_terminal (hn : P.m+(P.N+P.H) = n) :
    HEq (P.M x (P.N+P.H)) ((P.full x).submatrix P.σ P.σ) := by
  change HEq (block P.σ (P.m+(P.N+P.H)) (P.full x)) _
  rw [hn,block_full]

theorem M_bound (t : ℕ) (ht : P.m+t ≤ n) :
    (∑ i, energy (P.M x t i)) ≤ ∑ i, energy (P.full x i) := by
  let e := embed P.σ (P.m+t) ht
  have h (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) : (∑ i, f (e i)) ≤ ∑ j, f j := by
    rw [← sum_map]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    exact fun j _ _ => hf j
  apply le_trans _ (h (fun i => energy (P.full x i)) (fun _ => energy_nonneg _))
  refine sum_le_sum fun i _ => ?_
  unfold energy
  simp only [M,stream,block_apply P.σ ht]
  exact h (fun j => Complex.normSq (P.full x (e i) j)) (fun _ => Complex.normSq_nonneg _)

theorem charge_budget (hB : 1 ≤ B) (hε : 0 < ε) (hn : P.m+(P.N+P.H) = n)
    (hf : ∑ i, energy (P.full x i) ≤ B*n) :
    (∑ t ∈ range (P.N+P.H), charge (B/ε) (P.M x (t+1))) ≤ ε*n := by
  have hp : 0 < B := by linarith
  apply le_trans (charge_sum (show 0 ≤ B/ε by positivity) (P.M x) _
    (fun t ht => P.M_sub x (by omega)))
  rw [div_le_iff₀ (by positivity : 0 < B/ε)]
  apply ((P.M_bound x _ hn.le).trans hf).trans_eq
  field_simp


private theorem succeed (hB : 1 ≤ B) (hε : 0 < ε) (hn : P.m+(P.N+P.H) = n)
    (hb : P.b = threshold n P.N K) (hw : 0 < w) (hroom : n ≤ 4*(P.m-P.r-w))
    (hf : ∑ i, energy (P.full x i) ≤ B*n) (hs : P.Spread x)
    (t : ℕ) (ht : t < P.N+P.H) (ha : P.attempt t (P.height t x))
    (hpass : x ∉ P.fail t (P.height t x)) :
    success (P.M x t) (column (P.M x (t+1))) (P.M x (t+1) 0) w (P.height t x)
      (payment n P.N B K ε t (P.height t x) + charge (B/ε) (P.M x (t+1))) := by
  have ht' : P.m+t+1 ≤ n := by omega
  have hr := P.growth t x
  have hbp : 0 < B := by linarith
  have hcost : B/ε + 4*B ≤ Real.exp (payment n P.N B K ε t (P.height t x)) *
      (P.b t (P.height t x) / 1000)^2 := by
    rw [hb]
    exact payment_spec hB hε (by omega) _ _ _ _
  have hF : (∑ i, energy (P.M x t i)) ≤ ((P.m+t - P.height t x - w : ℕ) : ℝ) * (4*B) := by
    apply ((P.M_bound x t (by omega)).trans hf).trans
    have hh : (n : ℝ) ≤ 4 * ((P.m+t - P.height t x - w : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 4 * (P.m+t - P.height t x - w) by omega)
    linarith only [mul_le_mul_of_nonneg_left hh hbp.le]
  obtain ⟨hc,hx⟩ := hs t ht _ hr ha ht'
  rw [fail,failures,dif_pos ht'] at hpass
  apply charged_success _ _ hw (by omega) (by positivity) (by positivity) hcost hF
  · by_contra h
    exact hpass (Or.inl ⟨hc,h⟩)
  · by_contra h
    exact hpass (Or.inr ⟨hx,h⟩)

theorem charged (hB : 1 ≤ B) (hK : 0 ≤ K) (hε : 0 < ε) (hn : P.m+(P.N+P.H) = n)
    (hb : P.b = threshold n P.N K) (hw : 0 < w) (hroom : n ≤ 4*(P.m-P.r-w)) (hpos : 1 ≤ n)
    (hf : ∑ i, energy (P.full x i) ≤ B*n) (hs : P.Spread x)
    (h0 : 0 < active (P.M x 0) w P.r) :
    Charged n P.N P.H w (overhead B ε) (2*K) (overhead B ε + 2*K)
      (P.M x) (fun t => P.height t x) (fun t => charge (B/ε) (P.M x (t+1))) := by
  have ha := overhead_nonneg hB hε
  have hbp : 0 < B := by linarith
  have hh (t : ℕ) (ht : t < P.N+P.H) :
      Step (P.M x t) (P.M x (t+1)) w (P.height t x) (P.height (t+1) x)
        (payment n P.N B K ε t (P.height t x) + charge (B/ε) (P.M x (t+1))) := by
    refine ⟨P.M_sub x (by omega),?_⟩
    rw [height]
    split
    next hh => exact Or.inr ⟨rfl,P.succeed x hB hε hn hb hw hroom hf hs t ht hh.1 hh.2⟩
    exact Or.inl rfl
  refine ⟨hw,?_,h0,⟨ha,by positivity,by positivity⟩,fun t => charge_nonneg (by positivity) _,?_,?_⟩
  · change P.r+w ≤ P.m
    omega
  · intro t ht
    have ht' : t < P.N+P.H := by omega
    by_cases hj : (P.N-t)/16 < P.height t x
    · exact Or.inr ⟨hj,by simpa only [payment,ht,if_true] using hh t ht'⟩
    refine Or.inl ⟨P.M_sub x (by omega),Or.inl ?_⟩
    have hna : ¬P.attempt t (P.height t x) := fun h => h.elim (not_le.mpr ht) (fun h => hj h.2)
    simp only [height,hna,false_and,if_false]
  · intro t ht
    simpa only [payment,if_neg (show ¬ P.N+t < P.N by omega)] using hh (P.N+t) (by omega)

end
end SpectralEdge.Plant.Plan
