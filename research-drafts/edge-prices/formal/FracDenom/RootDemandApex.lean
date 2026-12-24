/-
The full range of root demands by adding one vertex.
-/
import FracDenom.RootDemandEndpoints

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

abbrev Point (V W : Type) := Option (Option (V ⊕ W))


def apartRoot (F : SimpleGraph (V ⊕ W)) : Point V W → Point V W → Prop
  | some x, some y => (rooted F).Adj x y
  | none, some (some _) | some (some _), none => True
  | _, _ => False

def apex (F : SimpleGraph (V ⊕ W)) : SimpleGraph (Point V W) where
  Adj := apartRoot F
  symm := by
    constructor
    rintro (_|(_|_)) (_|(_|_)) <;> simp [apartRoot,adj_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [apartRoot]

lemma apex_adj (x y) : (apex F).Adj x y ↔ apartRoot F x y := Iff.rfl

lemma apex_lower [Fintype Ω] [DecidableEq Ω] (f : Fold (apex F) Ω s)
    (h : f.joint none (some none) = s-d) (l : d ≤ s) :
    feasible F s d (Fintype.card Ω - s) := by
  let D := univ \ f.colors none
  have e : #D = Fintype.card Ω - s := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,f.size]
  rw [← e]
  apply portion D (fun v => f.colors (some v)) _ (fun _ _ a => f.separate a)
  rintro (_|i)
  · have u := card_sdiff_add_card_inter (f.colors (some none)) (f.colors none)
    rw [f.size,inter_comm,show #(f.colors none ∩ f.colors (some none)) = s-d from h] at u
    rw [show f.colors (some none) ∩ D = f.colors (some none) \ f.colors none by
      ext; simp [D]]
    change d ≤ _
    omega
  have p : Disjoint (f.colors (some (some i))) (f.colors none) := f.separate trivial
  have u : f.colors (some (some i)) ⊆ D :=
    fun _ r => mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp p r⟩
  rw [inter_eq_left.mpr u,f.size]
  exact le_rfl

end FracDenom.RootDemand
