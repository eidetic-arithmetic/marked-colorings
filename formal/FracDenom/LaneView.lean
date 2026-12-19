/-
The links that skip empty squares stay on their lines, so they leave
the same exterior quadrant clear as in the complete array.
-/
import FracDenom.LaneWidth
import FracDenom.BoardFan

open SimpleGraph
namespace FracDenom.Board.Lane
open Tile PlanarEmbed

variable {n w : ℕ}

def includeV (x : Vertex n w) : (numbering n w).Vertex := (x.1.val,x.2)

theorem include_tip (x : Label n w) :
    includeV ((tracks n w).tip x) = (numbering n w).tracks.tip x := by
  change (Subtype.val (preferred x),_) = ((numbering n w).preferred x,_)
  unfold preferred Numbering.preferred
  by_cases e : rank x = 0
  · rw [ite_eq_left e,ite_eq_left (show (numbering n w).num x = 0 from e)]
    rfl
  · rw [ite_eq_right e,ite_eq_right (show (numbering n w).num x ≠ 0 from e)]
    rfl

theorem clear (G : SimpleGraph (Label n w)) :
    Clear ((tracks n w).network G) (layout n w).position 1000 (numbering n w).ceiling := by
  intro x y e
  rcases e with rfl | h | h
  · exact (numbering n w).clear G (includeV x) (includeV x) (Or.inl rfl)
  · exact (numbering n w).clear G (includeV x) (includeV y) (Or.inr
      (Or.inl ⟨congrArg Subtype.val h.1,h.2⟩))
  have hp : ((layout n w).position x).1 = ((layout n w).position y).1 ∨
      ((layout n w).position x).2 = ((layout n w).position y).2 := by
    rcases h with h|h
    · exact h.parallel
    · exact h.parallel.imp Eq.symm Eq.symm
  have single (z : Vertex n w) : ((layout n w).position z).1 ≤ 1000 ∨
      ((layout n w).position z).2 ≤ (numbering n w).ceiling :=
    ((numbering n w).clear G (includeV z) (includeV z) (Or.inl rfl)).imp And.left And.left
  rcases hp with hp | hp <;> rcases single x with l|l <;> rcases single y with r|r <;>
    first | exact Or.inl ⟨l,r⟩ | exact Or.inr ⟨l,r⟩ | grind

abbrev first (n w : ℕ) : Label n w := (0,0)
abbrev last (n w : ℕ) : Label n w := (Fin.last n,Fin.last w)

theorem visible {x : Label n w} (e : x ≠ first n w) :
    View (layout n w).position 1000 (numbering n w).ceiling
      ((tracks n w).tip (first n w)) ((tracks n w).tip x) := by
  have h := (numbering n w).view (x := x) e
  rw [← include_tip,← include_tip] at h
  exact h

theorem spoke (G : SimpleGraph (Label n w)) {x : Label n w} (hx : x ≠ first n w) :
    let K := (tracks n w).network G
    let u := (tracks n w).tip (first n w)
    let v := (tracks n w).tip x
    ¬ K.Adj u v ∧ IsStraightLineEmbedding (K ⊔ edge u v) (layout n w).position ∧
      DegLE (K ⊔ edge u v) 4 ∧ PathwidthLE (K ⊔ edge u v) (2*span w-1+1) :=
  ⟨(clear G).nonedge (visible hx),
    (clear G).single ((layout n w).embedded _) (visible hx),
    test_degree ((tracks n w).degree G) ((tracks n w).tip_degree _ _)
      ((tracks n w).tip_degree _ _),((strip G).pathwidth (Nat.succ_pos _)).sup_edge _ _⟩

end FracDenom.Board.Lane
