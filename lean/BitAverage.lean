module

public import Bernoulli

/-! # Integrating out one Bernoulli coordinate -/

@[expose] public section

namespace SpectralEdge.BitAverage
open Bernoulli Function MeasureTheory Finset
noncomputable section

abbrev Index (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def refresh (e : Index n) (p : Ω n × Bool) : Ω n × Bool :=
  (update p.1 e p.2, p.1 e)

theorem invol (e : Index n) : Involutive (refresh e) := by
  rintro ⟨ω,b⟩
  simp [refresh]

def average (d : ℝ) (e : Index n) (f : Ω n → ℝ) (ω : Ω n) : ℝ :=
  ∑ b : Bool, (bit d n).real {b} * f (update ω e b)

theorem average_eq (d : ℝ) (e : Index n) (f : Ω n → ℝ) (ω : Ω n) :
    average d e f ω =
      prob d n * f (update ω e true) + (1-prob d n) * f (update ω e false) := by
  rw [average,Fintype.sum_bool,Measure.real,Measure.real,bit_true,bit_false,
    ENNReal.toReal_ofReal (prob_nonneg d n), ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_le d n))]

private theorem atom (d : ℝ) (ω : Ω n) :
    (law d n).real {ω} = ∏ e, (bit d n).real {ω e} := by
  rw [Measure.real,law, ← Set.univ_pi_singleton ω,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem swap_weight (d : ℝ) (e : Index n) (ω : Ω n) (b : Bool) :
    (law d n).real {update ω e b} * (bit d n).real {ω e} =
      (law d n).real {ω} * (bit d n).real {b} := by
  rw [atom,atom, ← prod_erase_mul _ _ (mem_univ e),update_self,
    ← prod_erase_mul univ (fun a => (bit d n).real {ω a}) (mem_univ e)]
  have hp : (∏ a ∈ univ.erase e, (bit d n).real {update ω e b a}) =
      ∏ a ∈ univ.erase e, (bit d n).real {ω a} := by
    exact prod_congr rfl fun a ha => by rw [update_of_ne (mem_erase.mp ha).1]
  rw [hp,mul_right_comm]

theorem mean_same (d : ℝ) (e : Index n) (f : Ω n → ℝ) :
    (∫ ω, average d e f ω ∂law d n) = ∫ ω, f ω ∂law d n := by
  let F (p : Ω n × Bool) := (law d n).real {p.1} * (bit d n).real {p.2} * f p.1
  have h := Equiv.sum_comp (Involutive.toPerm _ (invol e)) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro ω _
    rw [average,mul_sum]
    apply sum_congr rfl
    intro b _
    change _ = (law d n).real {update ω e b} * (bit d n).real {ω e} * f (update ω e b)
    rw [swap_weight,mul_assoc]
  · apply sum_congr rfl
    intro ω _
    simp only [F,Fintype.sum_bool,Measure.real,bit_true,bit_false,
      ENNReal.toReal_ofReal (prob_nonneg d n), ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_le d n))]
    ring

end
end SpectralEdge.BitAverage
