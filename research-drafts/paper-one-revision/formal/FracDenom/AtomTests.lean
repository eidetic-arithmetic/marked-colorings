/-
A comparison against a scalar price is enough. In particular
the auxiliary graphs may have smaller fractional slopes.
-/
import FracDenom.AtomLaw
import FracDenom.AtomPeak

open Finset
namespace FracDenom.Atoms
open Swing Interpolation

variable {T : AddSubmonoid ℕ} {t s d c r : ℕ} {E : Finset ℕ} {g : ℕ → ℕ}

theorem isolate (h : First T d) (hc : 3 ≤ c) (hr : r ≤ c)
    (ht : 0 < t) (hd : t < d) (hg : Price g)
    (hp : g t = r*t+2) (hu : ∀ s, s ≠ t → g s ≤ base r T s) :
    Price (bump (base c T) t) := by
  have hb := price hc h.pos h.mem
  convert hb.maximum (hg.add (Price.linear (c-r))) using 1
  funext s
  have hm := Nat.mul_le_mul_right s hr
  simp only [bump,base,Nat.sub_mul]
  split
  · subst s
    rw [hp,gap_one (show t ∉ T from fun e => hd.not_ge (h.least t ht e))]
    omega
  rename_i e
  have hh := hu s e
  unfold base at hh
  omega

theorem earlier (h : First T d) (ht : 0 < t) (hd : t < d) (hl : s < t) :
    small t s ≤ base 8 T s ∧ full t s ≤ base 11 T s := by
  unfold base
  rcases eq_zero_or_pos s with rfl|hs
  · have := zero ht
    omega
  rw [gap_one (show s ∉ T from fun e => (hl.trans hd).not_ge (h.least s hs e))]
  exact before ht hl

theorem small_test (h : First T d) (hc : 8 ≤ c) (ht : 0 < t) (hd : t < d)
    (he : 2*t ∉ T) : Price (bump (base c T) t) := by
  refine isolate h (by omega) hc ht hd (prices ht).1 (peak ht).1 fun s e => ?_
  rcases lt_or_gt_of_ne e with hl|hl
  · exact (earlier h ht hd hl).1
  have hh := (after ht hl).1
  unfold base
  by_cases hw : s = 2*t
  · subst s
    simpa [gap_one he] using hh
  simp only [hw,ite_false] at hh
  omega

theorem full_test (h : First T d) (hc : 11 ≤ c) (ht : 0 < t) (hd : t < d) :
    Price (bump (base c T) t) := by
  refine isolate h (by omega) hc ht hd (prices ht).2 (peak ht).2 fun s e => ?_
  rcases lt_or_gt_of_ne e with hl|hl
  · exact (earlier h ht hd hl).2
  exact (after ht hl).2.trans (Nat.le_add_right ..)

theorem independent (h : First T d) (hc : 8 ≤ c) (he : 0 ∉ E)
    (hw : ∀ t ∈ E, t < d → 2*t ∈ T → 11 ≤ c) :
    Universal (base c T) E ↔ ∀ t ∈ E, t < d ∨ Atom T t := by
  refine ⟨fun hu _ ht => necessary h hu ht,fun ha => ?_⟩
  have hr : 3 ≤ c := by omega
  apply (universal_iff (room hr _) _).mpr
  refine ⟨price hr h.pos h.mem,fun t ht => ?_⟩
  have hp : 0 < t := Nat.pos_of_ne_zero fun e => he (e ▸ ht)
  rcases ha t ht with hd|hd
  · by_cases m : 2*t ∈ T
    · exact full_test h (hw t ht hd m) hp hd
    exact small_test h hc hp hd m
  exact remove h hr hp hd

theorem classify (h : First T d) (hc : 11 ≤ c) (he : 0 ∉ E) :
    Universal (base c T) E ↔ ∀ t ∈ E, t < d ∨ Atom T t :=
  independent h (by omega) he (fun _ _ _ _ => hc)

def tailMonoid (d : ℕ) : AddSubmonoid ℕ where
  carrier := {s | s = 0 ∨ d ≤ s}
  zero_mem' := Or.inl rfl
  add_mem' := by simp only [Set.mem_ofPred_eq]; intros; omega

theorem tail_first (hd : 0 < d) : First (tailMonoid d) d := by
  refine ⟨hd,Or.inr le_rfl,fun s hs hm => ?_⟩
  exact Or.resolve_left hm hs.ne'

theorem earliest (hc : 11 ≤ c) (hd : 0 < d) (L : ℕ) :
    Universal (base c (tailMonoid d)) (Icc 1 L) ↔ L < 2*d := by
  constructor
  · intro hu
    apply hu.double hd
    rw [base,base,gap_iff.mpr (show 2*d ∈ tailMonoid d from Or.inr (by omega)),
      gap_iff.mpr (tail_first hd).mem]
    ring
  intro hl
  apply (classify (tail_first hd) hc (by simp)).mpr
  intro t ht
  have he := mem_Icc.mp ht
  rcases lt_or_ge t d with h|h
  · exact Or.inl h
  right
  refine ⟨Or.inr h,fun a ha b hb hab => ?_⟩
  change a = 0 ∨ d ≤ a at ha
  change b = 0 ∨ d ≤ b at hb
  omega

end FracDenom.Atoms
