/-
A two-bit address test and a two-bit test of the sign of a matrix
entry. The tests agree with the entire encoded address.
-/
import FracDenom.RadixWord

namespace FracDenom.Radix.Grid
open Branch

variable {A B : Type} {n s : ℕ} (G : Grid A n) {u : Input A B → Bool} {j : Place n}

def spot (B : Type) (i : Place n) : Test (Input A B) := fun a =>
  a (key true (G.order i).1) = true ∧ a (key false (G.order i).2) = true

def pos (B : Type) (i : Place n) : Test (Input A B) := fun a =>
  a (mask true (G.order i).1) = true ↔ a (mask false (G.order i).2) = true

theorem local_spot (B : Type) (i : Place n) : Local 2 (G.spot B i) :=
  (variable_bit _ _).and (variable_bit _ _)

theorem local_pos (B : Type) (i : Place n) : Local 2 (G.pos B i) :=
  (variable_bit _ _).iff (variable_bit _ _)

variable {G}

theorem At.spot (h : G.At u j) (i : Place n) : G.spot B i u ↔ j = i := by
  rw [Grid.spot,(h true).1,(h false).1,← G.order.injective.eq_iff,Prod.ext_iff]
  simp [part]

theorem At.pos (h : G.At u j) (i : Place n) : G.pos B i u ↔ G.entry i j = 1 := by
  rw [Grid.pos,(h true).2,(h false).2]
  simp only [part,ite_true,Bool.false_eq_true,ite_false,entry,pair]
  rcases G.sign (G.order i).1 (G.order j).1 with e|e <;>
    rcases G.sign (G.order i).2 (G.order j).2 with f|f <;> norm_num [e,f]

theorem At.neg (h : G.At u j) (i : Place n) : (¬ G.pos B i u) ↔ G.entry i j = -1 := by
  rw [h.pos]
  rcases G.signs i j with e|e <;> norm_num [e]

end FracDenom.Radix.Grid
