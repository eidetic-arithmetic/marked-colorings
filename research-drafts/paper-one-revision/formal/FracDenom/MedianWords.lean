/-
Walks in the tree of reduced words. Moving over the same letter twice cancels.
-/
import FracDenom.Defs

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}

def Clean : List Ω → Prop
  | [] => True
  | x :: p => p.head? ≠ some x ∧ Clean p

def move (x : Ω) : List Ω → List Ω
  | [] => [x]
  | a :: p => if x = a then p else x :: a :: p

theorem move_fresh (h : p.head? ≠ some x) : move x p = x :: p := by
  cases p with
  | nil => rfl
  | cons a p =>
    have : x ≠ a := fun e => h (by rw [e]; rfl)
    simp [move,this]

theorem move_same (x : Ω) (p : List Ω) : move x (x::p) = p := by simp [move]

theorem Clean.move (h : Clean p) (x : Ω) : Clean (Median.move x p) := by
  by_cases he : p.head? = some x
  · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp he
    rw [move_same]
    exact (show _ ∧ _ from h).2
  rw [move_fresh he]
  exact ⟨he,h⟩

theorem twice (h : Clean p) (x : Ω) : move x (move x p) = p := by
  by_cases he : p.head? = some x
  · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp he
    rw [move_same,move_fresh (show _ ∧ _ from h).1]
  rw [move_fresh he,move_same]

theorem move_bounds (x : Ω) (p : List Ω) :
    (move x p).length ≤ p.length+1 ∧ p.length ≤ (move x p).length+1 := by
  cases p with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons a p => rw [move]; split <;> simp; omega

theorem move_grow (h : p.length < (move x p).length) :
    p.head? ≠ some x ∧ move x p = x::p := by
  have he : p.head? ≠ some x := by
    intro e
    obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp e
    simp [move_same] at h
  exact ⟨he,move_fresh he⟩

def follow : List Ω → List Ω → List Ω
  | [], q => q
  | x::p, q => follow p (move x q)

theorem Clean.follow (h : Clean q) (p : List Ω) : Clean (Median.follow p q) := by
  induction p generalizing q with
  | nil => exact h
  | cons x p ih => exact ih (h.move x)

theorem follow_move (h : Clean q) (x : Ω) (p : List Ω) :
    follow (move x p) q = follow p (move x q) := by
  by_cases he : p.head? = some x
  · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp he
    rw [move_same,follow,twice h]
  rw [move_fresh he,follow]

theorem follow_append (p q r : List Ω) :
    follow (p ++ q) r = follow q (follow p r) := by
  induction p generalizing r with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,follow,follow,ih]

end FracDenom.Median
