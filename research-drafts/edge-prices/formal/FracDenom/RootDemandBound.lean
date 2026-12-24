/-
Selecting the side whose excluded lists have larger union.
-/
import FracDenom.RootDemandRead

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}

variable [Fintype Ω] (f : Fold (doubled F) Ω s)


omit [Fintype Ω] in
lemma big_union (hb : #B = s) (hc : #C = s) (hd : #(A \ B) = d) :
    s+(d+1)/2 ≤ #(A ∪ C) ∨ s+(d+1)/2 ≤ #(B ∪ C) := by
  have p := card_union_add_card_inter (A ∪ C) (B ∪ C)
  have q : #C ≤ #((A ∪ C) ∩ (B ∪ C)) := card_le_card (by
    intro i h
    exact mem_inter.mpr ⟨mem_union_right _ h,mem_union_right _ h⟩)
  have r : #(A ∪ B) ≤ #(A ∪ C ∪ (B ∪ C)) := card_le_card
    (union_subset_union subset_union_left subset_union_left)
  have w := card_sdiff_add_card A B
  omega

omit [Fintype Ω] in
lemma top_bound (p : Bool) (hd : #(f.colors a \ f.colors b) = d) :
    s + d ≤ #(far f p \ sideTop f p) + #(sideTop f p) := by
  have v := card_sdiff_add_card (f.colors a) (f.colors b)
  rw [hd,f.size,add_comm] at v
  rw [card_sdiff_add_card,v]
  apply card_le_card
  cases p <;> simp [far,sideTop] <;> intro i t <;> simp at * <;> tauto

theorem lower [Fintype V] [Fintype W] (hd : #(f.colors a \ f.colors b) = d) :
    s + (d+1)/2 + price F s (d/2) ≤ Fintype.card Ω := by
  have k : ∃ p, s+(d+1)/2 ≤ #(sideTop f p) := by
    rcases big_union (f.size b) (f.size c) hd with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨p,h⟩ := k
  have t := top_bound f p hd
  have v := limit (increase (side f p) (d/2))
  have q := card_le_univ (sideTop f p)
  omega

end FracDenom.RootDemand
