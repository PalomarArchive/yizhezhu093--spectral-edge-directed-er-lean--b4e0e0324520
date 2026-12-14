module

public import Endpoints
public import EscapeBounds

/-! ## Uniform small-ball control without an extraction or endpoint assumption -/

@[expose] public section

noncomputable section
namespace SpectralEdge.Profile
open Filter Topology Real MeasureTheory Cavity
variable {d s : ℝ} {η F : ℕ → ℝ} {p : Filter ℕ} [p.NeBot]
    {L : ∀ n, Law d s (η n) (F n)} {S : Shape d}

/-- Finite-η weight inequality. This has no limit inputs. -/
def Balanced {e f : ℝ} (A : Law d s e f) : Prop :=
  1 ≤ 2 * (A.P.real {ω | 1 < A.X ω} + e +
      s * (∫ ω, if 1 ≤ A.U ω then (A.U ω)⁻¹ else 0 ∂A.P) +
      d * (∫ ω, if A.X ω ≤ 1 then A.X ω else 0 ∂A.P)) +
    (A.P.real {ω | A.U ω < 1})^2 + d*(A.P.real {ω | 1 < A.X ω})^2

def bound (d s e x y z : ℝ) := 2 * (x+e+s*y+d*z)

theorem finite_bound {e f t : ℝ} (A : Law d s e f) (hd : 0 < d) (hs : 0 < s)
    (ht : 0 < t) (ht' : t < 1) (hb : Balanced A) :
    1 ≤ 2*((A.u 1 + 6*(A.u 2-A.u 1))+e+
      s*(t + 6*(A.y 2-A.y t))+d*(6*(A.u 2-A.u 1))) +
      (1-A.y 1 + 6*(A.y 2-A.y 1))^2 + d*(A.u 1 + 6*(A.u 2-A.u 1))^2 := by
  have hx := EscapeBounds.largeX A hs
  have hu := EscapeBounds.smallU A
  refine le_trans hb (add_le_add (add_le_add ?_ (pow_le_pow_left₀
    measureReal_nonneg hu 2)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ measureReal_nonneg hx 2) hd.le))
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hx le_rfl)
      (mul_le_mul_of_nonneg_left (EscapeBounds.truncInv A ht ht') hs.le))
      (mul_le_mul_of_nonneg_left (EscapeBounds.truncX A hs) hd.le)) (by norm_num)

theorem Along.zero (h : Along L p S) (hd : 0 < d) (hs : 0 < s)
    (he : Tendsto η p (𝓝 0)) (hb : ∀ n, Balanced (L n)) : S.a = 0 := by
  by_contra ha
  have ha' := lt_of_le_of_ne S.a_nonneg (Ne.symm ha)
  obtain ⟨ea,eb⟩ := h.endpoints hs
  have hab := Moment.two_point hd ha' S.a_le_b ea eb
  have hu (t : ℝ) (ht : 0 < t) : S.u t = S.a := by
    exact le_antisymm ((S.upper t).trans hab.ge) (S.lower ht)
  have hy (t : ℝ) (ht : 0 < t) : S.y t = 1 - exp (-(d*S.a)) := by
    rw [Shape.y, hu t ht]; rfl
  have hf (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      1 ≤ 2 * (S.a + s*t) + exp (-(d*S.a)) ^ 2 + d*S.a^2 := by
    have h2 : (0:ℝ) < 2 := by norm_num
    have xu := ((h.u 2 h2).sub (h.u 1 one_pos)).const_mul 6
    have xl := (h.u 1 one_pos).add xu
    have yu := ((h.y 2 h2).sub (h.y 1 one_pos)).const_mul 6
    have yl := ((h.y 1 one_pos).const_sub 1).add yu
    have yt := (((h.y 2 h2).sub (h.y t ht)).const_mul 6).const_add t
    have hh := (((((xl.add he).add (yt.const_mul s)).add (xu.const_mul d)).const_mul 2).add
      (yl.pow 2)).add ((xl.pow 2).const_mul d)
    have hi := ge_of_tendsto hh (Eventually.of_forall fun n =>
      finite_bound (L n) hd hs ht ht' (hb n))
    simpa only [hu 1 one_pos, hu 2 h2, hy 1 one_pos, hy 2 h2, hy t ht,
      sub_self, mul_zero, add_zero, sub_sub_cancel] using hi
  rw [← hab] at ea
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((((ht.const_mul s).const_add S.a).const_mul 2).add_const
    (exp (-(d*S.a)) ^ 2)).add_const (d*S.a^2)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hi := ge_of_tendsto hl ((hp.and (ht.eventually_lt_const one_pos)).mono
    (fun t h => hf t h.1 h.2))
  rw [mul_zero, add_zero] at hi
  exact (not_lt.mpr hi) (Moment.two_point_deficit hd ha' ea)

/-- If a bad sequence existed, the transform of its sums would stay at
least 1/d at each fixed scale. Its large-scale limit is strictly smaller. -/
theorem impossible (L : ∀ n, Law d s (η n) (F n))
    (hd : 1 < d) (hs : 0 < s) (hsd : s < d)
    (he : ∀ n, 0 < η n) (he0 : Tendsto η atTop (𝓝 0))
    (hb : ∀ n, Balanced (L n))
    (δ : ℕ → ℝ) (hp : ∀ n, 0 < δ n) (hz : Tendsto δ atTop (𝓝 0))
    (hbad : ∀ n, 1 / (d + δ n) < (L n).P.real {ω | (L n).U ω ≤ δ n}) :
    False := by
  obtain ⟨p, hp', S, hle, h⟩ := shape_exists L hs he0
  have hd' := zero_lt_one.trans hd
  have ha := h.zero hd' hs (he0.mono_left hle) hb
  have hx := (h.endpoints hs).2
  rw [ha, mul_zero, neg_zero, exp_zero, one_mul] at hx
  have hgap := Moment.subcritical_atom hd' (h.positive hd hs hsd he) hx
  have hu := hz.mono_left hle
  have hc : Tendsto (fun n => 1 / (d + δ n)) p (𝓝 (1/d)) := by
    have h1 : Tendsto (fun n => (1 : ℝ) / (d + δ n)) p (𝓝 (1 / (d + 0))) :=
      tendsto_const_nhds.div (hu.const_add d) (by simpa using hd'.ne')
    simpa only [add_zero] using h1
  have htest (a : ℝ) (ha : 0 < a) : 1/d ≤ 1 - S.y a := by
    have ht := (hu.const_mul a).const_sub 1
    have hl := hc.mul ht
    have hh : ∀ᶠ n in p, 1/(d+δ n)*(1-a*δ n) ≤ 1-(L n).y a := by
      filter_upwards [(hu.const_mul a).eventually_lt_const
        (by simp : a*0 < 1)] with n hn
      exact (mul_le_mul_of_nonneg_right (hbad n).le (sub_nonneg.mpr hn.le)).trans
        (EscapeBounds.small_ball (L n) (hp n) ha)
    simpa using le_of_tendsto_of_tendsto hl ((h.y _ ha).const_sub 1) hh
  have hh := ge_of_tendsto (S.y_infty.const_sub 1)
    ((eventually_gt_atTop 0).mono htest)
  rw [poisson, sub_sub_cancel] at hh
  exact (not_le_of_gt hgap) hh

end SpectralEdge.Profile
end
