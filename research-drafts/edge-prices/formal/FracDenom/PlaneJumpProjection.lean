/-
Every three-coloring identifying the marks gives a projection to nine positions.
-/
import FracDenom.PlaneJumpCode

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


def Independent (G : SimpleGraph V) (a b : V) :=
  ∀ i j, G.Adj a i → G.Adj b i → G.Adj a j → G.Adj b j → ¬G.Adj i j

structure Projection (G : SimpleGraph V) (a b : V) (f : V → Fin 9) : Prop where
  first : ∀ x, f x = 0 ↔ x = a
  second : ∀ x, f x = 1 ↔ x = b
  common : ∀ x, f x = 7 ∨ f x = 8 → G.Adj a x ∧ G.Adj b x
  sends : ∀ ⦃x y⦄, (G ⊔ edge a b).Adj x y → wall.Adj (f x) (f y)

lemma high_label (h : Ends G a b F) {x : V} {r : Node (Fin 2) (meet G a b)}
    (p : Place G a b F x r) (v : label (inherited h) r = 7 ∨ label (inherited h) r = 8) :
    G.Adj a x ∧ G.Adj b x := by
  cases r with
  | left i | right i => fin_cases i <;> simp [label] at v
  | key w => rw [show x = w.val from p]; exact w.property
  | _ => simp [label] at v

theorem project (h : Ends G a b F) (k : Independent G a b) : ∃ f, Projection G a b f := by
  choose g u using exists_place G a b F
  let z := label (inherited h)
  have q : ∀ x y, ¬ (core G a b).Adj x y :=
    fun x y => k _ _ x.property.1 x.property.2 y.property.1 y.property.2
  have i : z (g a) = 0 := (endpoints _ _).1.mpr (first_place h (u a))
  have j : z (g b) = 1 := (endpoints _ _).2.mpr (second_place h (u b))
  refine ⟨fun x => z (g x),fun x => ⟨?_,fun e => e.symm ▸ i⟩,
    fun x => ⟨?_,fun e => e.symm ▸ j⟩,fun x => high_label h (u x),?_⟩
  · intro t
    have w := u x
    rw [(endpoints _ _).1.mp t] at w
    exact w
  · intro t
    have w := u x
    rw [(endpoints _ _).2.mp t] at w
    exact w
  intro x y e
  rcases e with e|e
  · exact compress _ q (place_edge h (u x) (u y) e)
  rcases (edge_adj ..).mp e with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩ <;> rw [i,j] <;> decide

end FracDenom.PlaneJump
