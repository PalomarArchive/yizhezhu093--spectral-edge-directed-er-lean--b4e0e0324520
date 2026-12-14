module

public import TraceExcess
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.Defs

/-!
# Functional words are repetitions of a cycle

A functional support prescribes the next vertex at each step. The
minimal period is its number of vertices and divides the length. For
each fixed period m there are at most n^m such words: their first m
letters determine the full word.
-/

@[expose] public section

namespace SpectralEdge.TraceLimit
open Function Bernoulli MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

variable {k n : ℕ} [NeZero k] {d : ℝ}
def step (k : ℕ) [NeZero k] (i : Fin k) := i+1

theorem nat_fin (i : Fin k) : Fin.ofNat k i.val = i := by
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

theorem trajectory {w : Fin k → Fin n} {f : Fin n → Fin n}
    (h : ∀ i, w (step k i) = f (w i)) (j : Fin k) (l : ℕ) :
    w (j + Fin.ofNat k l) = f^[l] (w j) := by
  induction l with
  | zero => simp [Fin.ofNat]
  | succ l ih =>
    have h1 : Fin.ofNat k (l + 1) = Fin.ofNat k l + 1 := by
      ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [h1, ← add_assoc, ← step, h, ih, Function.iterate_succ_apply']

theorem orbit {w : Fin k → Fin n} {f : Fin n → Fin n}
    (h : ∀ i, w (step k i) = f (w i)) (l : ℕ) :
    w (Fin.ofNat k l) = f^[l] (w 0) := by
  simpa only [zero_add] using trajectory h 0 l

theorem first_period {w : Fin k → Fin n} {f : Fin n → Fin n}
    (h : ∀ i, w (step k i) = f (w i)) :
    (vs w).card = minimalPeriod f (w 0) ∧
      0 < minimalPeriod f (w 0) ∧ minimalPeriod f (w 0) ∣ k := by
  have hp : IsPeriodicPt f k (w 0) := by
    change f^[k] (w 0) = w 0
    rw [← orbit h, show Fin.ofNat k k = 0 by ext; simp [Fin.ofNat]]
  have hpos := hp.minimalPeriod_pos (NeZero.pos k)
  let m := minimalPeriod f (w 0)
  let g (j : Fin m) := f^[j.val] (w 0)
  have hi : Function.Injective g := fun i j he =>
    Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp he)
  have he : vs w = univ.image g := by
    ext x
    simp only [vs, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨⟨j.val % m,Nat.mod_lt _ hpos⟩,?_⟩
      exact iterate_mod_minimalPeriod_eq.trans
        ((orbit h j.val).symm.trans (congrArg w (nat_fin j)))
    · rintro ⟨j,rfl⟩
      exact ⟨_,orbit h j.val⟩
  refine ⟨?_,hpos,hp.minimalPeriod_dvd⟩
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

def repeatWord (k : ℕ) [NeZero k] {m : ℕ} (hm : 0 < m) (u : Fin m → Fin n)
    (i : Fin k) := u ⟨i.val % m,Nat.mod_lt _ hm⟩

theorem functional_repeat {w : Fin k → Fin n} (hw : Functional (step k) w) {m : ℕ}
    (hm : 0 < m) (hc : (vs w).card = m) : ∃ u, repeatWord k hm u = w := by
  obtain ⟨f,h⟩ := hw
  obtain ⟨he,_⟩ := first_period h
  have ht : m = minimalPeriod f (w 0) := hc.symm.trans he
  clear hc
  subst m
  refine ⟨fun j => f^[j.val] (w 0),?_⟩
  funext i
  exact iterate_mod_minimalPeriod_eq.trans
    ((orbit h i.val).symm.trans (congrArg w (nat_fin i)))

def family (k n : ℕ) [NeZero k] :=
  univ.filter fun w : Fin k → Fin n => Functional (step k) w

theorem family_bound (n m : ℕ) (k : ℕ) [NeZero k] :
    ((family k n).filter fun w => (vs w).card = m).card ≤ n^m := by
  by_cases hm : 0 < m
  · have hs : Set.SurjOn (repeatWord (n := n) k hm)
        ↑(univ : Finset (Fin m → Fin n))
        ↑((family k n).filter fun w => (vs w).card = m) := by
      intro w hw
      obtain ⟨hf,hc⟩ := mem_filter.mp hw
      obtain ⟨u,hu⟩ := functional_repeat (mem_filter.mp hf).2 hm hc
      exact ⟨u,mem_univ _,hu⟩
    simpa only [card_univ, Fintype.card_fun,Fintype.card_fin] using
      card_le_card_of_surjOn _ hs
  · have he : ((family k n).filter fun w => (vs w).card = m) = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      obtain ⟨hf,hc⟩ := mem_filter.mp hw
      obtain ⟨f,hf⟩ := (mem_filter.mp hf).2
      obtain ⟨he,hp,_⟩ := first_period hf
      omega
    rw [he,card_empty]
    exact Nat.zero_le _

theorem family_divisor {w : Fin k → Fin n} (h : w ∈ family k n) :
    (vs w).card = k ∨ 2*(vs w).card ≤ k := by
  obtain ⟨f,hf⟩ := (mem_filter.mp h).2
  obtain ⟨he,hp,hd⟩ := first_period hf
  rw [he]
  obtain ⟨q,hq⟩ := hd
  have hk := NeZero.pos k
  by_cases h1 : q = 1
  · exact Or.inl (by simpa [h1] using hq.symm)
  have h2 : 2 ≤ q := by
    by_cases h0 : q = 0
    · simp [h0] at hq
      omega
    omega
  exact Or.inr ((Nat.mul_le_mul_right _ h2).trans_eq ((Nat.mul_comm _ _).trans hq.symm))

end
end SpectralEdge.TraceLimit
