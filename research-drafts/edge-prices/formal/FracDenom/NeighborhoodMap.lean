/-
A homomorphism extends the two marks and every common neighbor.
-/
import FracDenom.NeighborhoodPlaces

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable {G : SimpleGraph V} {x y u v : V} {F : V → Option I}


variable {r q : Node I (meet G x y)}

lemma first_place (h : Ends G x y F) (p : Place G x y F x r) : r = a := by
  have v := (placed_color h p).trans h.first
  cases r <;> simp [row,Place,h.distinct] at *

lemma second_place (h : Ends G x y F) (p : Place G x y F y r) : r = b := by
  have v := (placed_color h p).trans h.second
  cases r <;> simp [row,Place,h.distinct.symm] at *

lemma place_edge (h : Ends G x y F) (p : Place G x y F u r) (l : Place G x y F v q)
    (e : G.Adj u v) :
    (graph (core G x y) (inherited h)).Adj r q := by
  have d : row (inherited h) r ≠ row (inherited h) q := by
    rw [placed_color h p,placed_color h l]
    exact h.proper e
  cases r <;> cases q <;> simp [adj,relation,row,Place] at p l d ⊢ <;> try exact d
  all_goals subst_vars
  all_goals first | exact e | exact (p.2 e.symm).elim | exact (l.2 e).elim

lemma key_place (h : Ends G x y F) (w : meet G x y) (p : Place G x y F w.val r) :
    r = key w := by
  have v := (placed_color h p).trans (inherited_eq h w).symm
  cases r <;> simp [row,Place] at p v ⊢
  · exact (p.2 w.property.2).elim
  · exact (p.2 w.property.1).elim
  exact Subtype.ext p.symm

theorem hom (h : Ends G x y F) :
    ∃ g : G →g graph (core G x y) (inherited h), g x = a ∧ g y = b ∧
      ∀ w : meet G x y, g w.val = key w := by
  choose f p using exists_place G x y F
  exact ⟨⟨f,fun {i j} e => place_edge h (p i) (p j) e⟩,first_place h (p x),
    second_place h (p y),fun w => key_place h w (p w.val)⟩

end FracDenom.Neighborhood
