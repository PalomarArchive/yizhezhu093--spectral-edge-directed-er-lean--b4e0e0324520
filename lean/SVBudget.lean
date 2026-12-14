module

public import SVTests
public import SVPermute

/-! ## A walk with additive charges

Debit a nonnegative amount R t at each exposure. Applying the original
two-epoch estimate to cost minus the cumulative debit requires no
uniform maximum on individual exposures. -/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset Filter Topology

variable {m n N H w : ℕ} {A K B ε : ℝ}
variable {M : ∀ t : ℕ, Mat (m+t) (m+t)} {X : ℕ → ℕ} {R : ℕ → ℝ}

structure Charged (n N H w : ℕ) (A K B : ℝ) (M : ∀ t : ℕ, Mat (m+t) (m+t))
    (X : ℕ → ℕ) (R : ℕ → ℝ) : Prop where
  width : 0 < w
  room : X 0 + w ≤ m
  start : 0 < active (M 0) w (X 0)
  constants : 0 ≤ A ∧ 0 ≤ K ∧ 0 ≤ B
  Rnonneg : ∀ t, 0 ≤ R t
  first : ∀ t < N,
    Step (M t) (M (t+1)) w (X t) (X (t+1)) 0 ∨
      ((N-t)/16 < X t ∧ Step (M t) (M (t+1)) w (X t) (X (t+1))
        (A + K * Real.sqrt ((n:ℝ)/X t) + R t))
  second : ∀ t < H, Step (M (N+t)) (M (N+t+1)) w (X (N+t)) (X (N+t+1))
    (B * Real.sqrt n + R (N+t))

def net (M : ∀ t : ℕ, Mat (m+t) (m+t)) (X : ℕ → ℕ) (R : ℕ → ℝ) (w t : ℕ) :=
  cost (M t) w (X t) - ∑ i ∈ range t, R i

namespace Charged
variable (h : Charged n N H w A K B M X R)
include h

theorem valid {t : ℕ} (ht : t ≤ N+H) :
    X t + w ≤ m+t ∧ 0 < active (M t) w (X t) := by
  obtain ⟨ha,hk,hb⟩ := h.constants
  induction t with
  | zero => exact ⟨h.room,h.start⟩
  | succ t ih =>
    obtain ⟨hr,hp⟩ := ih (by omega)
    suffices ∃ d : ℝ, 0 ≤ d ∧ Step (M t) (M (t+1)) w (X t) (X (t+1)) d by
      obtain ⟨_,hd,hs⟩ := this
      have hh := hs.advance hd h.width hr hp
      exact ⟨hh.1,hh.2.1⟩
    have hr' := h.Rnonneg t
    by_cases ht' : t < N
    · rcases h.first t ht' with hs | ⟨_,hs⟩
      · exact ⟨0,le_rfl,hs⟩
      · exact ⟨_,by positivity,hs⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht')
    exact ⟨_,by positivity,h.second u (by omega)⟩

theorem early (t : ℕ) (ht : t < N) :
    net M X R w (t+1) ≤ net M X R w t ∨
      ((N-t)/16 < X t ∧ net M X R w (t+1) ≤
        net M X R w t + A + K * Real.sqrt ((n:ℝ)/X t)) := by
  obtain ⟨hr,hp⟩ := h.valid (t := t) (by omega)
  have ht' := h.Rnonneg t
  rw [net,net,sum_range_succ]
  rcases h.first t ht with hs | ⟨hx,hs⟩
  · exact Or.inl (by linarith only [ht',(hs.advance le_rfl h.width hr hp).2.2])
  obtain ⟨ha,hk,_⟩ := h.constants
  exact Or.inr ⟨hx,by linarith only [(hs.advance (by positivity) h.width hr hp).2.2]⟩

theorem late (t : ℕ) (ht : t < H) :
    net M X R w (N+t+1) ≤ net M X R w (N+t) + B * Real.sqrt n := by
  obtain ⟨hr,hp⟩ := h.valid (t := N+t) (by omega)
  have hh := ((h.second t ht).advance
    (add_nonneg (mul_nonneg h.constants.2.2 (Real.sqrt_nonneg _)) (h.Rnonneg _))
    h.width hr hp).2.2
  rw [net,net,sum_range_succ]
  linarith only [hh]

theorem terminal {T : Mat n n} (hn : m+(N+H) = n) (ht : HEq (M (N+H)) T)
    (hx : X (N+H) = 0) (I : Finset (Fin n)) (hi : I.card = w) :
    (∑ i ∈ I, -Real.log (Hermitization.singular T i)) ≤ cost (M (N+H)) w (X (N+H)) := by
  obtain ⟨hr,hp⟩ := h.valid (t := N+H) le_rfl
  rw [hx,zero_add] at hr
  rw [hx] at hp ⊢
  exact destination_of_heq hn ht hr hp I hi

end Charged

theorem charged_limit (hA : 0 ≤ A) (hK : 0 ≤ K) (B : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {m N w : ℕ} {M : ∀ t : ℕ, Mat (m+t) (m+t)}
      {X : ℕ → ℕ} {T : Mat n n} {R : ℕ → ℝ}, m+(N+Bottom.finish n) = n →
      HEq (M (N+Bottom.finish n)) T → (N:ℝ) ≤ ε^2*n →
      Charged n N (Bottom.finish n) w A K B M X R → cost (M 0) w (X 0) ≤ ε*n →
      (∑ i ∈ range (N+Bottom.finish n), R i) ≤ ε*n → X (N+Bottom.finish n) = 0 →
      ∀ I : Finset (Fin n), I.card = w →
        (∑ i ∈ I, -Real.log (Hermitization.singular T i)) ≤ (3+A+8*K)*ε*n := by
  filter_upwards [Bottom.total_cost (B := B) hA hK he he'] with n hn
  intro m N w M X T R heq ht hN h h0 hr hx I hi
  have hnet := hn N hN X (net M X R w) (by simpa [net] using h0) h.early h.late
  unfold net at hnet
  apply (h.terminal heq ht hx I hi).trans
  linarith only [hnet,hr]

end SpectralEdge.SingularUpdate
end
