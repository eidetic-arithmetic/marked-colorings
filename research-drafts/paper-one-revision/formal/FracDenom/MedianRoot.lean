/-
A label at the root is transported by toggling the letters of a reduced walk.
-/
import FracDenom.MedianBalance

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}
variable {A C R : Finset Ω}

def flip (x : Ω) (A : Finset Ω) := if x ∈ A then A.erase x else insert x A

theorem flip_twice (x : Ω) (A : Finset Ω) : flip x (flip x A) = A := by
  by_cases hx : x ∈ A
  · simp [flip,hx,insert_erase hx]
  simp [flip,hx]

theorem flip_new (h : x ∉ A) : flip x A = insert x A := ite_eq_right h

def root : List Ω → Finset Ω → Finset Ω
  | [], A => A
  | x::p, A => root p (flip x A)

theorem root_move (x : Ω) (p : List Ω) (A : Finset Ω) :
    root (move x p) A = root p (flip x A) := by
  by_cases he : p.head? = some x
  · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp he
    rw [move_same,root,flip_twice]
  rw [move_fresh he,root]

theorem root_step (hx : x ∉ A) (hy : y ∉ C) (he : insert x A = insert y C)
    (hw : move x p = move y q) : root p A = root q C := by
  have h (x : Ω) (p : List Ω) (A : Finset Ω) (hx : x ∉ A) :
      root (move x p) (insert x A) = root p A := by
    rw [← flip_new hx,root_move,flip_twice]
  rw [← h x p A hx,← h y q C hy,he,hw]

theorem root_one (he : move x p = []) (ha : x ∉ A) : root p A = insert x A := by
  have hh : root (move x p) (flip x A) = root p A := by rw [root_move,flip_twice]
  rw [he,root,flip_new ha] at hh
  exact hh.symm

theorem move_last (h : p ≠ []) (k : move x p ≠ []) : (move x p).getLast? = p.getLast? := by
  by_cases he : p.head? = some x
  · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp he
    rw [move_same] at k ⊢
    exact (last_cons x k).symm
  rw [move_fresh he,last_cons x h]

end FracDenom.Median
