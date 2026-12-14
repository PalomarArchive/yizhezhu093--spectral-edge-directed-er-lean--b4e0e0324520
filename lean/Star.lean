module

public import Transport

/-! An endpoint of the doubled tree, directly from its incident messages.
The quantities U and V here include η. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Star
open Real Finset Transport

def msg (r U V : ℝ) := V/(r^2+U*V)
def pair (r U V : ℝ) := r^2/(r^2+U*V)
def occ (x y : ℝ) := x*y/(1+x*y)
def near (r U V y : ℝ) := msg r (U-y) V
def far (r U V y : ℝ) := y*(1-msg r U V*y)

variable {η r U V y x : ℝ}
theorem msg_pos (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) : 0 < msg r U V :=
  div_pos hV (by positivity)
theorem msg_lt (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) :
    msg r U V * U < 1 := by
  rw [msg, div_mul_eq_mul_div, div_lt_one (by positivity : 0 < r^2+U*V)]
  nlinarith
theorem pair_pos (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) : 0 < pair r U V :=
  div_pos (sq_pos_of_pos hr) (by positivity)
theorem pair_lt (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) : pair r U V < 1 := by
  rw [pair, div_lt_one (by positivity : 0 < r^2+U*V)]
  exact lt_add_of_pos_right _ (mul_pos hU hV)
theorem occ_bounds (hx : 0 < x) (hy : 0 < y) : 0 < occ x y ∧ occ x y < 1 :=
  ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity : 0 < 1+x*y)).mpr
    (lt_add_of_pos_left _ zero_lt_one)⟩
theorem restore (hr : 0 < r) (hV : 0 < V) (hy : 0 < y) (hu : y < U) :
    msg r U V = near r U V y / (1+near r U V y*y) ∧
    far r U V y = y / (1+near r U V y*y) ∧
    msg r U V*y = occ (near r U V y) y := by
  have hn : 0 < near r U V y := msg_pos hr (sub_pos.mpr hu) hV
  have hh : 0 < 1+near r U V y*y := by positivity
  have ht : msg r U V = near r U V y / (1+near r U V y*y) := by
    rw [eq_div_iff hh.ne']
    have hu' := sub_pos.mpr hu
    have hU := hy.trans hu
    unfold near msg
    field_simp
    ring
  refine ⟨ht, ?_, ?_⟩
  · unfold far
    rw [ht]
    field_simp
    ring
  · rw [ht, div_mul_eq_mul_div, occ]

theorem flow_reduce {δ : ℝ} (hr : 0 < r) (hV : 0 < V) (hy : 0 < y) (hu : y < U) :
    flow (msg r U V) (far r U V y) δ = flow (near r U V y) y δ := by
  obtain ⟨hl, hg, _⟩ := restore hr hV hy hu
  have hn : 0 < near r U V y := msg_pos hr (sub_pos.mpr hu) hV
  have hh : 0 < 1+near r U V y*y := by positivity
  rw [hl, hg, flow, flow, log_div hn.ne' hh.ne', log_div hy.ne' hh.ne']
  ring

theorem pair_flow {δ : ℝ} (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) :
    flow (msg r U V) (msg r V U) δ = flow V U δ := by
  have hh : 0 < r^2+U*V := by positivity
  unfold msg flow
  rw [mul_comm V U, log_div hV.ne' hh.ne', log_div hU.ne' hh.ne']
  ring

theorem sum_rule (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) :
    pair r U V + msg r U V * U = 1 := by
  unfold pair msg
  field_simp

theorem pair_rule (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) :
    pair r U V * (1-pair r U V) = r^2 * msg r U V * msg r V U := by
  unfold pair msg
  rw [mul_comm V U]
  field_simp
  ring

end SpectralEdge.Star
end
