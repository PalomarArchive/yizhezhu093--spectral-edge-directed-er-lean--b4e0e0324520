module

public import Hole
public import TreeRadial
public import Secant

/-! Radiality only on a hypothetical hole is sufficient. -/

@[expose] public section

namespace SpectralEdge.LocalRadial
open MeasureTheory Metric Filter Topology Set TreeSpace

variable {f : ℝ → ℝ → ℝ} {L : ℂ → ℝ} {z : ℂ} {ε : ℝ}

theorem rotation {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun x : ℂ => u*x) volume volume := by
  have hn := norm_ne_zero_iff.mp (show ‖u‖ ≠ 0 by rw [hu]; norm_num)
  let A : ℂ →ₗᵢ[ℝ] ℂ := ⟨LinearMap.mul ℝ ℂ u, fun x => by
    change ‖u*x‖ = ‖x‖
    rw [norm_mul, hu, one_mul]⟩
  have hs : Function.Surjective A := fun x => ⟨x/u, mul_div_cancel₀ _ hn⟩
  exact (LinearIsometryEquiv.ofSurjective A hs).measurePreserving

theorem radial_on (h : ∀ᵐ w : ℂ ∂volume, Tendsto (f ‖w‖) (𝓝[>] 0) (𝓝 (L w)))
    (hc : ContinuousOn L (ball z ε)) (w : ℂ) (hw : w ∈ ball z ε)
    (v : ℂ) (hv : v ∈ ball z ε) (hn : ‖w‖ = ‖v‖) : L w = L v := by
  by_cases hw' : w = 0
  · have hv' : v = 0 := norm_eq_zero.mp (by rw [← hn, hw', norm_zero])
    rw [hw', hv']
  let u := v/w
  have hu : ‖u‖ = 1 := by rw [show u = v/w from rfl, norm_div, ← hn, div_self (norm_ne_zero_iff.mpr hw')]
  have e : u*w = v := div_mul_cancel₀ _ hw'
  have h' := (rotation hu).quasiMeasurePreserving.ae h
  let S := ball z ε ∩ (fun x => u*x) ⁻¹' ball z ε
  have ho : IsOpen S := isOpen_ball.inter (isOpen_ball.preimage (continuous_const.mul continuous_id))
  have hae : L =ᵐ[volume.restrict S] (fun x => L (u*x)) := by
    apply ae_restrict_of_ae
    filter_upwards [h, h'] with x hx hx'
    change Tendsto (f ‖u*x‖) (𝓝[>] 0) (𝓝 (L (u*x))) at hx'
    rw [norm_mul, hu, one_mul] at hx'
    exact tendsto_nhds_unique hx hx'
  have hL := Measure.eqOn_open_of_ae_eq hae ho (hc.mono inter_subset_left)
    (hc.comp (continuous_const.mul continuous_id).continuousOn (fun _ hmem => hmem.2))
  exact (hL (show w ∈ S from ⟨hw, by change u*w ∈ ball z ε; rwa [e]⟩)).trans (congrArg L e)

theorem radial_point {r : ℝ} (z : ℂ) (hr : 0 < r) :
    ∃ w : ℂ, ‖w‖ = r ∧ dist w z = |r - ‖z‖| := by
  obtain ⟨u, hu, he⟩ := Radial.direction z
  refine ⟨(r : ℂ)*u, by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr], ?_⟩
  rw [dist_eq_norm]
  conv_lhs => rhs; rhs; rw [he]
  rw [← sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem dense {a C k : ℝ}
    (h : ∀ᵐ w : ℂ ∂volume, Tendsto (f ‖w‖) (𝓝[>] 0) (𝓝 (L w)))
    (hs : ∀ w ∈ ball z a, L w = C + k * Real.log ‖w‖)
    (hz : a < ‖z‖)
    (x y : ℝ) (hx : ‖z‖ - a < x) (hxy : x < y) (hy : y < ‖z‖ + a) :
    ∃ r ∈ Ioo x y, Tendsto (f r) (𝓝[>] 0) (𝓝 (C + k * Real.log r)) := by
  obtain ⟨r, hl, hu⟩ := exists_between hxy
  obtain ⟨w, hw, he⟩ := radial_point z (show 0 < r by linarith)
  let S := ball z a ∩ (fun v : ℂ => ‖v‖) ⁻¹' Ioo x y
  have ho : IsOpen S := isOpen_ball.inter (isOpen_Ioo.preimage continuous_norm)
  have hn : S.Nonempty := by
    refine ⟨w, ?_, ?_⟩
    · rw [mem_ball, he, abs_lt]; constructor <;> linarith
    · exact (show ‖w‖ ∈ Ioo x y from hw.symm ▸ (show r ∈ Ioo x y from ⟨hl,hu⟩))
  by_contra ht
  apply (ho.measure_pos volume hn).ne'
  refine measure_mono_null ?_ (ae_iff.mp h)
  intro v hv hlim
  exact ht ⟨‖v‖, hv.2, by rw [← hs v hv.1]; exact hlim⟩

end SpectralEdge.LocalRadial
