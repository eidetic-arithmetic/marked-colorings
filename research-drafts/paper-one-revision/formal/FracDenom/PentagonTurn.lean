/-
Signed displacement agrees along the two sides of a square.
Parallel walks may differ at up to two positions at each time.
-/
import FracDenom.PentagonStates

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a b c d : State} {i : Site}

def next (a b : State) := (diff a b).card ≤ 1

theorem next.reverse (h : next a b) : next b a := by
  have he : diff b a = diff a b := by ext; rw [mem_diff,mem_diff ]; tauto
  rwa [next,he]

theorem next.small (h : next a b) : -1 ≤ delta a b ∧ delta a b ≤ 1 :=
  (trace_bounds a b).1 h

theorem next.back (h : next a b) : delta a b = -delta b a := by
  have hh := h.small
  have he := h.reverse.small
  unfold delta at *
  omega

theorem parallel_step (e : next a b) (f : next c d)
    (h : (diff a c).card ≤ 2) (g : (diff b d).card ≤ 2) :
    delta a b + delta b d = delta a c + delta c d := by
  obtain ⟨u,v,k⟩ := (trace_bounds a c).2.1 h
  obtain ⟨u',v',k'⟩ := (trace_bounds b d).2.1 g
  have hu := e.small
  have hv := f.small
  have hh : -9 ≤ delta a b + delta b d - delta a c - delta c d ∧
      delta a b + delta b d - delta a c - delta c d ≤ 9 := by
    by_cases m : delta a c = -4 ∨ delta a c = 4
    · by_cases n : delta b d = -4 ∨ delta b d = 4
      · have := (trace_bounds a b).2.2 e (k m).1 (k' n).1
        omega
      omega
    omega
  unfold delta at *
  omega

theorem square (e : next a b) (f : next c d) (h : next a c) (g : next b d) :
    delta a b + delta b d = delta a c + delta c d :=
  parallel_step e f (le_trans h (by decide)) (le_trans g (by decide))

def turn (a : State) : State := (a.1-1,a.2)

theorem turn_sees : sees (turn a) i ↔ sees a (i+1) := by
  simp only [turn,sees]
  rw [eq_sub_iff_add_eq,sub_add_cancel,add_left_inj]

theorem rotate : ∀ a b : State, delta (turn a) (turn b) = delta a b := by
  decide +kernel

theorem shifted : ∀ a : State, (code (turn a)-code a)%10 = 8 := by decide +kernel

end FracDenom.Pentagon
