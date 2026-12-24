/-
Doubling precisely the non-neighbors and adding a common center.
-/
import FracDenom.RootDemandAssemble

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}


def joined (F : SimpleGraph (V ⊕ W)) : Node V W → Node V W → Prop
  | a, .left _ | .left _, a | b, .right _ | .right _, b => True
  | c, .left _ | .left _, c | c, .right _ | .right _, c => True
  | a, .key _ | .key _, a | b, .key _ | .key _, b | c, .key _ | .key _, c => True
  | .left i, .left j | .left i, .right j | .right i, .left j | .right i, .right j =>
    F.Adj (.inl i) (.inl j)
  | .left i, .key v | .right i, .key v => F.Adj (.inl i) (.inr v)
  | .key v, .left i | .key v, .right i => F.Adj (.inr v) (.inl i)
  | .key u, .key v => F.Adj (.inr u) (.inr v)
  | _, _ => False

def doubled (F : SimpleGraph (V ⊕ W)) : SimpleGraph (Node V W) where
  Adj := joined F
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [joined,adj_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [joined]

lemma adjacent (x y) : (doubled F).Adj x y ↔ joined F x y := Iff.rfl

theorem neighbors (F : SimpleGraph (V ⊕ W)) (x : Node V W) :
    (doubled F).Adj a x ∧ (doubled F).Adj b x ↔ ∃ w, x = key w := by
  cases x <;> simp [adjacent,joined]

def outer (D : V ⊕ W → Finset Ω) : Node V W → Finset Ω
  | .left i | .right i => D (.inl i)
  | .key w => D (.inr w)
  | _ => ∅

def pick (p : Bool) : V ⊕ W → Node V W
  | .inl i => if p then .left i else .right i
  | .inr w => key w

lemma pick_edge (p : Bool) {i j} (h : F.Adj i j) :
    (doubled F).Adj (pick p i) (pick p j) := by
  cases i <;> cases j <;> cases p <;> exact h

lemma pick_center (p : Bool) (i) : (doubled F).Adj c (pick p i) := by
  cases i <;> cases p <;> trivial

lemma pick_end (p : Bool) (i) :
    (doubled F).Adj (if p then a else b) (pick p i) := by
  cases i <;> cases p <;> trivial

end FracDenom.RootDemand
