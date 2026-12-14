module

public import SVDestination
public import BottomScale

/-! ## Deterministic assembly of the two-epoch walk

A path starts at an m-by-m block and exposes one column and row
at a time. X t is the number of omitted singular values below the
window. For X t = 0 a successful transition exposes only the row in
the product bound, keeping the window at the bottom.
-/

@[expose] public section

noncomputable section
namespace SpectralEdge.SingularUpdate
open Matrix Finset Filter Topology

variable {m n N H w : ℕ} {A K B ε : ℝ}
variable {M : ∀ t : ℕ, Mat (m+t) (m+t)} {X : ℕ → ℕ}

structure Path (n N H w : ℕ) (A K B : ℝ) (M : ∀ t : ℕ, Mat (m+t) (m+t))
    (X : ℕ → ℕ) : Prop where
  width : 0 < w
  room : X 0 + w ≤ m
  start : 0 < active (M 0) w (X 0)
  constants : 0 ≤ A ∧ 0 ≤ K ∧ 0 ≤ B
  first : ∀ t < N,
    Step (M t) (M (t+1)) w (X t) (X (t+1)) 0 ∨
      ((N-t)/16 < X t ∧ Step (M t) (M (t+1)) w (X t) (X (t+1))
        (A + K * Real.sqrt ((n:ℝ)/X t)))
  second : ∀ t < H, Step (M (N+t)) (M (N+t+1)) w (X (N+t)) (X (N+t+1))
    (B * Real.sqrt n)

namespace Path
variable (h : Path n N H w A K B M X)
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
    by_cases ht' : t < N
    · rcases h.first t ht' with hs | ⟨_,hs⟩
      · exact ⟨0,le_rfl,hs⟩
      · exact ⟨_,by positivity,hs⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht')
    exact ⟨_,by positivity,h.second u (by omega)⟩

theorem early (t : ℕ) (ht : t < N) :
    cost (M (t+1)) w (X (t+1)) ≤ cost (M t) w (X t) ∨
      ((N-t)/16 < X t ∧ cost (M (t+1)) w (X (t+1)) ≤
        cost (M t) w (X t) + A + K * Real.sqrt ((n:ℝ)/X t)) := by
  obtain ⟨hr,hp⟩ := h.valid (t := t) (by omega)
  rcases h.first t ht with hs | ⟨hx,hs⟩
  · exact Or.inl (by simpa using (hs.advance le_rfl h.width hr hp).2.2)
  obtain ⟨ha,hk,_⟩ := h.constants
  rw [add_assoc]
  exact Or.inr ⟨hx,(hs.advance (by positivity) h.width hr hp).2.2⟩

theorem late (t : ℕ) (ht : t < H) :
    cost (M (N+t+1)) w (X (N+t+1)) ≤ cost (M (N+t)) w (X (N+t)) + B * Real.sqrt n := by
  obtain ⟨hr,hp⟩ := h.valid (t := N+t) (by omega)
  exact ((h.second t ht).advance (mul_nonneg h.constants.2.2 (Real.sqrt_nonneg _))
    h.width hr hp).2.2

theorem cumulative :
    cost (M (N+H)) w (X (N+H)) ≤
      cost (M 0) w (X 0) + A*N + 8*K*Real.sqrt n*Real.sqrt N + H*B*Real.sqrt n :=
  Bottom.full_cost n N H h.constants.1 h.constants.2.1 X
    (fun t => cost (M t) w (X t)) h.early h.late

theorem terminal {T : Mat n n} (hn : m+(N+H) = n) (ht : HEq (M (N+H)) T)
    (hx : X (N+H) = 0) (I : Finset (Fin n)) (hi : I.card = w) :
    (∑ i ∈ I, -Real.log (Hermitization.singular T i)) ≤ cost (M (N+H)) w (X (N+H)) := by
  obtain ⟨hr,hp⟩ := h.valid (t := N+H) le_rfl
  rw [hx,zero_add] at hr
  rw [hx] at hp ⊢
  exact destination_of_heq hn ht hr hp I hi

end Path

/-- At the concrete final scale, the closed walk gives the bound for
every cardinality-w subset required by the lower logarithmic tail. -/
theorem path_limit (hA : 0 ≤ A) (hK : 0 ≤ K) (B : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {m N w : ℕ} {M : ∀ t : ℕ, Mat (m+t) (m+t)}
      {X : ℕ → ℕ} {T : Mat n n}, m+(N+Bottom.finish n) = n →
      HEq (M (N+Bottom.finish n)) T → (N:ℝ) ≤ ε^2*n →
      Path n N (Bottom.finish n) w A K B M X → cost (M 0) w (X 0) ≤ ε*n →
      X (N+Bottom.finish n) = 0 →
      ∀ I : Finset (Fin n), I.card = w →
        (∑ i ∈ I, -Real.log (Hermitization.singular T i)) ≤ (2+A+8*K)*ε*n := by
  filter_upwards [Bottom.total_cost (B := B) hA hK he he'] with n hn
  intro m N w M X T heq ht hN h h0 hx I hi
  exact (h.terminal heq ht hx I hi).trans (hn N hN X
    (fun t => cost (M t) w (X t)) h0 h.early h.late)

end SpectralEdge.SingularUpdate
end
