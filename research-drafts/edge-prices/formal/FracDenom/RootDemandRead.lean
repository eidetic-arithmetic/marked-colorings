/-
A side of the doubled graph supplies a root coloring avoiding the center and one mark.
-/
import FracDenom.RootDemandDouble

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}

variable [Fintype Ω] (f : Fold (doubled F) Ω s)


def sideTop (p : Bool) := f.colors (if p then a else b) ∪ f.colors c

def far (p : Bool) := f.colors (if p then b else a)

def readLists (p : Bool) : Option (V ⊕ W) → Finset Ω
  | some i => f.colors (pick p i)
  | none => far f p

omit [DecidableEq Ω] [Fintype Ω] in
lemma read_edges (p : Bool) ⦃i j⦄ (h : (rooted F).Adj i j) :
    Disjoint (readLists f p i) (readLists f p j) := by
  rcases i with _|i <;> rcases j with _|j
  · exact False.elim h
  · cases j with
    | inl _ => exact False.elim h
    | inr _ => exact f.separate (by cases p <;> trivial)
  · cases i with
    | inl _ => exact False.elim h
    | inr _ => exact f.separate (by cases p <;> trivial)
  exact f.separate (pick_edge p h)

lemma side (p : Bool) :
    feasible F s #(far f p \ sideTop f p) (Fintype.card Ω - #(sideTop f p)) := by
  let D := univ \ sideTop f p
  have w : #D = Fintype.card Ω - #(sideTop f p) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [← w]
  apply portion D (readLists f p) _ (read_edges f p)
  rintro (_|i)
  · have v : readLists f p none ∩ D = far f p \ sideTop f p := by ext; simp [D,readLists]
    rw [v]; exact le_rfl
  have q : Disjoint (readLists f p (some i)) (sideTop f p) :=
    disjoint_union_right.mpr ⟨f.separate (pick_end p i).symm,f.separate (pick_center p i).symm⟩
  have sub : readLists f p (some i) ⊆ D :=
    fun _ r => mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp q r⟩
  rw [inter_eq_left.mpr sub]
  exact (f.size _).ge

end FracDenom.RootDemand
