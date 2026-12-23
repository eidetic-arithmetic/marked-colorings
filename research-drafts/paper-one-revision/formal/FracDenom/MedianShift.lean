/-
Moving the origin across one edge shortens all the words in the corresponding branch.
-/
import FracDenom.MedianCompare

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}

def shift (x : Ω) (p : List Ω) := follow p.reverse [x]

theorem clean_shift (x : Ω) (p : List Ω) : Clean (shift x p) :=
  Clean.follow (by simp [Clean] : Clean [x]) _

theorem shift_cons (x y : Ω) (p : List Ω) :
    shift x (y::p) = move y (shift x p) := by
  rw [shift,List.reverse_cons,follow_append,follow,follow]
  rfl

theorem shift_move (x y : Ω) (p : List Ω) :
    shift x (move y p) = move y (shift x p) := by
  by_cases he : p.head? = some y
  · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp he
    rw [move_same,shift_cons,twice (clean_shift ..)]
  rw [move_fresh he,shift_cons]

theorem shift_bound (x : Ω) (p : List Ω) : (shift x p).length ≤ p.length+1 := by
  induction p with
  | nil => exact le_refl _
  | cons a p ih =>
    rw [shift_cons,List.length_cons]
    exact (move_bounds ..).1.trans (Nat.succ_le_succ ih)

theorem shift_short (he : p.getLast? = some x) :
    (shift x p).length+1 ≤ p.length := by
  induction p with
  | nil => simp at he
  | cons a p ih =>
    by_cases hn : p = []
    · subst p
      have h : a = x := by simpa using he
      subst a
      rw [shift_cons,show shift x [] = [x] by rfl,move_same]
      exact le_refl _
    rw [last_cons a hn] at he
    rw [shift_cons,List.length_cons]
    exact Nat.succ_le_succ ((move_bounds ..).1.trans (ih he))

theorem shift_cost (x : Ω) (p : List Ω) :
    (shift x p).length + (if p.getLast? = some x then 2 else 0) ≤ p.length+1 := by
  split
  · exact Nat.succ_le_succ (shift_short (by assumption))
  exact shift_bound ..

end FracDenom.Median
