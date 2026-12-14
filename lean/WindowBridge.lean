module

public import WindowSetup
public import PlantEndpoint
public import SpreadPhases
public import SpreadStream
public import UniqueRegular
public import PlantTerminal
public import PlantSchedule
public import PlantDrift
public import PlantCount
public import PlantSelection
public import Separation
public import HeavyReturn

@[expose] public section

set_option maxHeartbeats 900000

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

variable {u w t N : ℕ}

open Plant

theorem plan_spread (P : Plan n) (x : Grid n) (hω : ω = merge P.I P.A P.base x)
    (hreg : Unique.Regular P.I T κ K ω)
    (hs : Sep z B) (hz : P.z = z) (ha : 0 < a)
    (ha' : (1+‖z‖)*a ≤ 1) (haz : (1+‖z‖)*a ≤ ‖z‖)
    (hK : 1 ≤ K) (hκ : κ * exp 1 ≤ 1) (hB : 0 < B)
    (hL : 1 ≤ log n) (hj : 0 < Bottom.pause n / 200)
    (hj' : ((Bottom.pause n / 200 : ℕ):ℝ) ≤ log n ^ 2)
    (hjn : Bottom.pause n / 200 ≤ n) (hjk : ((Bottom.pause n / 200 : ℕ):ℝ) ≤ κ*n)
    (hb : P.b = Plan.threshold n P.N (walkRate a K B z))
    (hk : P.κ = κ/2) (h₀ : P.L = Bottom.pause n)
    (hr : P.r ≤ P.m) (hm : 0 < P.m)
    (hC : (n:ℝ)-P.I.card ≤ κ/2*n)
    (hI : ∀ k, P.m ≤ k → ∀ h : k ≤ n, P.I ⊆ inds (Plant.embed P.σ k h))
    (hT : ∀ t, P.N ≤ t → ∀ ht : P.m+t+1 ≤ n, Plant.embed P.σ (P.m+t+1) ht 0 ∈ T) :
    P.Spread x := by
  obtain ⟨hw,hw',han,_,hg,hg'⟩ := hreg
  have ha₁ : a ≤ (1+‖z‖)*a := le_mul_of_one_le_left ha.le
    (le_add_of_nonneg_right (norm_nonneg z))
  intro t ht u hu hatt h
  have h₁ : t < P.N → 4*(Bottom.pause n / 200) ≤ u := by
    unfold Plan.attempt at hatt
    omega
  have h₂ : u ≤ P.m+t := by omega
  have h₃ : 0 < P.m+t := by omega
  have hi := hI (P.m+t) (by omega) (by omega)
  have hpos : 0 < P.b t u := by rw [hb]; exact Plan.threshold_pos _ _ _ _ _
  have he (s) : P.M x s = Plant.block P.σ (P.m+s) (shifted z ω) := by
    rw [Plan.M,Plant.stream,hz,hω]
  rw [he,he,hk]
  constructor
  · intro hc
    have hgood : good P.I (Bottom.pause n / 200) κ (Unique.trans ω) := by
      intro S hjS hkS
      linarith [hg' S hjS hkS]
    refine both_phases (N := P.N) (t := t) (stream_adjoint (σ := P.σ) (ω := ω) (z := z) (p := P.m+t) (by omega)) (col_small hc)
      ha (by simpa using ha') (by simpa using haz) hK hκ hw' (square hi hgood) hj
      hB hL hj' hjn (fun _ => seed_square (sep_star hs) hB (ha₁.trans ha')) ?_
      hC h₁ h₂ h₃
    rw [hb,walkRate_star]
  · intro hc
    have hex := rectangular (h := Plant.embed P.σ (P.m+t+1) h 0) hi hg
    rw [← stream_inds h] at hex
    refine both_phases (N := P.N) (t := t) (stream_rect (σ := P.σ) (ω := ω) (z := z) h) (row_small _ h₂ (show 0 < (P.b t u/1000)^2 by positivity) hc)
      ha ha' haz hK hκ hw hex hj hB hL hj' hjn ?_ (by rw [hb]) hC h₁ (by omega) (by omega)
    intro ht'
    rw [stream_inds h]
    exact seed_rect hs hB (ha₁.trans ha') (ha₁.trans haz) hi (hT t ht' h) han hjk

end SpectralEdge.Spread
end

noncomputable section
namespace SpectralEdge.Plant
open MeasureTheory Filter Topology Finset Real Bernoulli Heavy SingularUpdate ModelMoment
open Bottom (pause finish)
variable {n : ℕ} {d D B K κ γ ε δ a α β b : ℝ} {z : ℂ}

variable {F L : ℝ}

def Init (z : ℂ) (L γ ε β : ℝ) (ω : Ω n) : Prop :=
  (∑ i, energy (shifted z ω i)) ≤ L*n ∧
    ∀ m : ℕ, n ≤ 2*m → ∀ e : Fin m ↪ Fin n, ∀ r w : ℕ, γ*n ≤ (r:ℝ) → r+w ≤ m →
    (w:ℝ) ≤ β*n → 0 < active ((shifted z ω).submatrix e e) w r ∧
      cost ((shifted z ω).submatrix e e) w r ≤ ε*n

def Ends (n : ℕ) (L F ε : ℝ) : Prop :=
  ∀ (P : Plan n) (x : Grid n) (w : ℕ),
    P.H = finish n → P.m+(P.N+P.H)=n → P.b = Plan.threshold n P.N F →
    0<w → n ≤ 4*(P.m-P.r-w) → (P.N:ℝ) ≤ ε^2*n →
    (∑ i, energy (P.full x i)) ≤ L*n → 0 < active (P.M x 0) w P.r →
    cost (P.M x 0) w P.r ≤ ε*n → P.Spread x → P.height (P.N+P.H) x = 0 →
    ∀ J : Finset (Fin n), J.card=w →
      ∑ i ∈ J, -Real.log (Hermitization.singular (P.full x) i) ≤
        (3 + Plan.overhead L ε + 16*F)*ε*n

theorem excludes (P : Plan n) (x : Grid n)
    (hroom : Room n κ D α β) (hend : Ends n L F ε)
    (hδ : (3 + Plan.overhead L ε + 16*F)*ε ≤ δ)
    (hstart : Init z L γ ε β (merge P.I P.A P.base x)) (hz : P.z = z)
    (hH : P.H = finish n) (hm : P.m+(P.N+P.H) = n)
    (hsize : 8*(P.N+finish n) ≤ n)
    (hr : P.r = P.N/8) (hγ : γ*n ≤ (P.r:ℝ)) (hb : P.b = Plan.threshold n P.N F)
    (hN : (P.N:ℝ) ≤ ε^2*n) (hsp : P.Spread x) (hzero : P.height (P.N+P.H) x = 0) :
    merge P.I P.A P.base x ∉ bad z α δ n := by
  subst z
  let w := ⌊α*n⌋₊+1
  have hs : 8*w ≤ n := hroom.short
  obtain ⟨hcost,hinit⟩ := hstart
  have hq : P.m ≤ n := by omega
  have h₀ : P.M x 0 = (P.full x).submatrix (embed P.σ P.m hq) (embed P.σ P.m hq) := by
    simp [Plan.M,stream,block,Plan.full,hq]
  have h': 0 < active (P.M x 0) w P.r ∧ cost (P.M x 0) w P.r ≤ ε*n := by
    rw [h₀]
    exact hinit P.m (by omega) _ P.r w hγ (by omega) hroom.width
  rintro ⟨J,hJ,hfail⟩
  have hu := hend P x w hH hm hb (by unfold w; omega) (by omega) hN hcost
    h'.1 h'.2 hsp hzero J hJ
  exact (not_lt_of_ge (hu.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))) hfail

end SpectralEdge.Plant
end

noncomputable section
namespace SpectralEdge.Plant
open MeasureTheory Filter Topology Finset Real Bernoulli Heavy SingularUpdate ModelMoment
open Bottom (pause finish)
variable {n : ℕ} {d D B K κ γ ε δ a α β b : ℝ} {z : ℂ}

variable {F L : ℝ} {N : ℕ} {T V I : Finset (Fin n)}

/-- After fixing tags and the other entries, failure with good initialization
and regularity forces the walk to end above zero. The singular values in
the event are those of the original (not reordered) matrix. -/
theorem window_conditional (s : Split d D n) (tag : Tag n) (base : Ω n)
    (hT : T.card = finish n) (hNV : N ≤ (accepted V tag).card)
    (hv : Disjoint V T) (hi : Disjoint I (V ∪ T))
    (hC : (n:ℝ)-I.card ≤ κ/2*n) (hsize : 8*(N+finish n) ≤ n)
    (hl : pause n ≤ N) (hγ : γ*n ≤ (↑(N/8:ℕ):ℝ)) (hN : (N:ℝ) ≤ ε^2*n)
    (hroom : Room n κ D α β) (hend : Ends n L F ε)
    (hδ : (3 + Plan.overhead L ε + 16*F)*ε ≤ δ)
    (hs : Spread.Sep z B) (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1)
    (haz : (1+‖z‖)*a ≤ ‖z‖) (hK : 1 ≤ K)
    (hk : 0 < κ) (hκ : κ * exp 1 ≤ 1) (hB : 0 < B)
    (hF : F = Spread.walkRate a K B z) (hD : 0 < D)
    (hD' : Plan.intensity (κ/2) ≤ D)
    (hc : 2 ≤ Plan.drift (κ/2) n)
    (hc' : Plan.drift (κ/2) n ^ 8 * (8000 / Real.sqrt ((κ/2) * intensity n)) ≤ 1) :
    (Measure.pi (rowLaw s (intensity n) T tag)).real
      {x | merge I (V ∪ T) base x ∈ bad z α δ n ∧
        Init z L γ ε β (merge I (V ∪ T) base x) ∧
        Unique.Regular I T κ K (merge I (V ∪ T) base x)} ≤
      1 / (2:ℝ)^(3*pause n) + 2 / (Plan.drift (κ/2) n)^4 := by
  let m := n-(N+finish n)
  have hn : m+(N+finish n) = n := by unfold m; omega
  obtain ⟨σ,h₁,h₂,_,hI,h₃⟩ := schedule hT hNV hv hi hn
  let P : Plan n := ⟨σ,I,V ∪ T,base,z,m,N,pause n,finish n,N/8,κ/2,Plan.threshold n N F⟩
  have hj := hroom.wait
  have ht := hroom.tail
  have hkp : 0 < κ/2 := by positivity
  have hp := P.terminal s T V tag h₁ h₂ rfl hi hv hn
    (show 4 ≤ pause n by omega) hl ht (show 4*(N/8) ≤ N+1 by omega)
    hkp (K := F) rfl hD hroom.top hroom.bot hroom.sparse
    (le_refl (2:ℝ)) hc (Plan.intensity_ok hkp hD') hc'
  refine le_trans (measureReal_mono ?_) hp
  rintro x ⟨hbad,hinit,hreg⟩ he
  have hlog : ((pause n/200:ℕ):ℝ) ≤ log n ^ 2 :=
    (Nat.cast_le.mpr (show pause n/200 ≤ finish n by omega)).trans
      (Nat.floor_le (by positivity))
  have hsp := Spread.plan_spread P x rfl hreg hs rfl ha ha' haz hK hκ hB hroom.logn
    (by omega) hlog (by omega) hroom.spread (by rw [← hF]) rfl rfl
    (show N/8 ≤ m by omega) (show 0 < m by omega) hC hI h₃
  exact excludes P x hroom hend hδ hinit rfl rfl hn hsize rfl hγ rfl hN hsp he hbad

end SpectralEdge.Plant
end

noncomputable section
namespace SpectralEdge.Plant
open MeasureTheory Filter Topology Finset Real Bernoulli Heavy SingularUpdate ModelMoment
open Bottom (pause finish)
variable {n : ℕ} {d D B K κ γ ε δ a α β b : ℝ} {z : ℂ}

variable {F L η u v : ℝ} {T : Finset (Fin n)}

theorem uniform (hd : 1 < d) (hT : T.card = finish n)
    (hroom : Room n κ D α β) (hend : Ends n L F ε)
    (hδ : (3 + Plan.overhead L ε + 16*F)*ε ≤ δ)
    (hs : Spread.Sep z B) (ha : 0 < a) (ha' : (1+‖z‖)*a ≤ 1)
    (haz : (1+‖z‖)*a ≤ ‖z‖) (hK : 1 ≤ K)
    (hk : 0 < κ) (hκ : κ * exp 1 ≤ 1) (hB : 0 < B)
    (hF : F = Spread.walkRate a K B z) (hD : d ≤ D)
    (hD' : Plan.intensity (κ/2) ≤ D)
    (hc : 2 ≤ Plan.drift (κ/2) n)
    (hc' : Plan.drift (κ/2) n ^ 8 * (8000 / Real.sqrt ((κ/2) * intensity n)) ≤ 1)
    (hreg : ∀ I : Finset (Fin n), Disjoint I T → (1-η)*n ≤ (I.card:ℝ) →
      (fixed d (intensity n) T).real {ω | ¬Unique.Regular I T κ K ω} ≤ u)
    (hsel : ∃ V I : Finset (Fin n), ∃ N : ℕ, Disjoint V T ∧ Disjoint I (V ∪ T) ∧
      (1-η)*n ≤ (I.card:ℝ) ∧ (n:ℝ)-I.card ≤ κ/2*n ∧
      (N:ℝ) ≤ chance D ^ 2 * V.card / 2 ∧
      exp (-(chance D)^2 * V.card / 10) ≤ v ∧
      pause n ≤ N ∧ γ*n ≤ (↑(N/8 : ℕ) : ℝ) ∧ (N:ℝ) ≤ ε^2*n ∧
      8*(N+finish n) ≤ n) :
    (fixed d (intensity n) T).real (bad z α δ n \ {ω | ¬Init z L γ ε β ω}) ≤
      u + ((1 / (2:ℝ)^(3*pause n) + 2 / (Plan.drift (κ/2) n)^4) + v) := by
  obtain ⟨V,I,N,hv,hi,hI,hC,hl,hv',hp,hγ,hN,hsize⟩ := hsel
  have hD₀ := (zero_lt_one.trans hd).trans_le hD
  obtain ⟨s⟩ := split_exists (show Params d D n from
    ⟨hd,hD,by linarith only [hD₀,hroom.top]⟩)
  let E : Set (Ω n) := {ω | ω ∈ bad z α δ n ∧ Init z L γ ε β ω ∧ Unique.Regular I T κ K ω}
  have hu := hreg I (Disjoint.mono_right subset_union_right hi) hI
  have hv₀ := transfer s (intensity n) T V I hi.symm E hl
    (show 0 ≤ 1 / (2:ℝ)^(3*pause n) + 2 / (Plan.drift (κ/2) n)^4 by positivity)
    (fun tag ht base => window_conditional s tag base hT ht hv hi hC hsize hp hγ hN hroom hend
      hδ hs ha ha' haz hK hk hκ hB hF hD₀ hD' hc hc')
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hu (hv₀.trans (add_le_add le_rfl hv'))))
  rintro ω ⟨hw,hw'⟩
  by_cases hr : Unique.Regular I T κ K ω
  · exact Or.inr ⟨hw,not_not.mp hw',hr⟩
  exact Or.inl hr

theorem window_of_initialization (hd : 1 < d) (hz : z ≠ 0) (hB : 0 < B) (hs : Spread.Sep z B)
    (hready : ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∃ β : ℝ, 0 < β ∧
      Tendsto (fun n => law d n {ω | ¬Init z (4*d+2*‖z‖^2) γ ε β ω}) atTop (𝓝 0)) :
    Bottom.window z (mixture d) := by
  intro δ hδ b hb
  obtain ⟨η,κ,K,hη,hk,hκ,hK,u,_,hu,hreg⟩ := Unique.regular hd
  have hkp : 0 < κ/2 := by positivity
  let a := min 1 ‖z‖ / (1+‖z‖)
  have ha : 0 < a := by
    have h := norm_pos_iff.mpr hz
    unfold a
    positivity
  have hmul : (1+‖z‖)*a = min 1 ‖z‖ := mul_div_cancel₀ _ (by positivity)
  let L := 4*d + 2*‖z‖^2
  have hL : 1 ≤ L := by unfold L; nlinarith [sq_nonneg ‖z‖]
  let F := Spread.walkRate a K B z
  have hF : 0 < F := Spread.walkRate_pos ha hK _ _
  let D := max d (Plan.intensity (κ/2))
  have hε : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ 1 ∧
      (3 + Plan.overhead L ε + 16*F)*ε ≤ δ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
      (Plan.overhead_small hL F).eventually_lt_const hδ] with ε he he₁ he₂
    exact ⟨he,he₁.le,he₂.le⟩
  obtain ⟨ε,he,he₁,he₂⟩ := hε.exists
  obtain ⟨γ,hγ,v,_,hv,hsel⟩ := selection hη hk he D
  obtain ⟨β,hβ,hinit⟩ := hready γ ε hγ he
  obtain ⟨α,ha₁,ha₂⟩ := exists_between
    (show 0 < min b (min β (1/8:ℝ)) by positivity)
  have hα := lt_min_iff.mp ha₂
  have hα' := lt_min_iff.mp hα.2
  refine ⟨α,ha₁,hα.1.le,?_⟩
  let E (n : ℕ) := {ω : Ω n | ¬Init z L γ ε β ω}
  have hevent : Tendsto (fun n => (law d n).real (E n)) atTop (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero,E,L]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hinit
  have hh := hu.add ((Plan.error_small hkp).add hv)
  rw [zero_add,zero_add] at hh
  refine bad_limit (z := z) (a := α) (ε := δ) hd E _ hevent hh ?_
  filter_upwards [hreg,hsel,eventually_room hk D ha₁ hα'.1 hα'.2,
    Plan.endpoint hL hF.le he he₁,Plan.drift_cost hkp] with n hr hs' hrm hen hdc
  intro T hT
  exact uniform (η := η) hd hT hrm hen he₂ hs ha (hmul.le.trans (min_le_left _ _))
    (hmul.le.trans (min_le_right _ _)) hK hk hκ hB rfl (le_max_left _ _) (le_max_right _ _)
    hdc.1 hdc.2 (fun I hi hi' => hr I T hi hi' hT) (hs' T hT)

end SpectralEdge.Plant
end
