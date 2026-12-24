/-
Positions of the vertices in a graph with a proper coloring identifying the marks.
-/
import FracDenom.NeighborhoodValues

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable {G : SimpleGraph V} {x y u v : V} {F : V → Option I}


abbrev meet (G : SimpleGraph V) (x y : V) : Set V := {v | G.Adj x v ∧ G.Adj y v}

abbrev core (G : SimpleGraph V) (x y : V) := G.induce (meet G x y)

structure Ends (G : SimpleGraph V) (x y : V) (F : V → Option I) : Prop where
  proper : Proper G F
  distinct : x ≠ y
  first : F x = none
  second : F y = none

lemma Ends.present (h : Ends G x y F) (w : meet G x y) :
    (F w).isSome := by
  have p := h.proper w.property.1
  rw [h.first] at p
  cases e : F w <;> simp_all

def inherited (h : Ends G x y F) (w : meet G x y) : I :=
  (F w).get (h.present w)

lemma inherited_eq (h : Ends G x y F) (w : meet G x y) :
    some (inherited h w) = F w :=
  Option.some_get _

theorem Ends.proper_inherited (h : Ends G x y F) : Proper (core G x y) (inherited h) := by
  intro u v a b
  exact h.proper a (by change F u.val = F v.val; rw [← inherited_eq h u,← inherited_eq h v,b])

def Place (G : SimpleGraph V) (x y : V) (F : V → Option I) (v : V) :
    Node I (meet G x y) → Prop
  | a => v = x
  | b => v = y
  | c => F v = none ∧ v ≠ x ∧ v ≠ y
  | .left i => F v = some i ∧ ¬ G.Adj y v
  | .right i => F v = some i ∧ ¬ G.Adj x v
  | .key w => v = w.val

lemma exists_place (G : SimpleGraph V) (x y : V) (F : V → Option I) (v : V) :
    ∃ r, Place G x y F v r := by
  by_cases a' : v = x
  · exact ⟨a,a'⟩
  by_cases b' : v = y
  · exact ⟨b,b'⟩
  cases e : F v with
  | none => exact ⟨c,e,a',b'⟩
  | some i =>
    by_cases p : G.Adj y v
    · by_cases q : G.Adj x v
      · exact ⟨key ⟨v,q,p⟩,rfl⟩
      exact ⟨.right i,e,q⟩
    exact ⟨.left i,e,p⟩

lemma placed_color (h : Ends G x y F) {r : Node I (meet G x y)} (p : Place G x y F v r) :
    row (inherited h) r = F v := by
  cases r with
  | a => exact (congrArg F (show v = x from p) |>.trans h.first).symm
  | b => exact (congrArg F (show v = y from p) |>.trans h.second).symm
  | c => exact p.1.symm
  | left _ => exact p.1.symm
  | right _ => exact p.1.symm
  | key w => exact (inherited_eq h w).trans (congrArg F (show v = w.val from p).symm)

end FracDenom.Neighborhood
