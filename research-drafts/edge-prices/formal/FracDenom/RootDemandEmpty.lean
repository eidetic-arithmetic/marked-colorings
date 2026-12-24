/-
When the root is isolated the marked price reads the entire original price sequence.
-/
import FracDenom.RootDemandDirect

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}


theorem apex_named [Fintype V] [Fintype W] [Fintype Ω]
    (ha : #A = s) (hb : #B = s) (hd : #(A \ B) = d) :
    PairSets (apex F) none (some none) s A B ↔ s+price F s d ≤ Fintype.card Ω := by
  have v := card_sdiff_add_card_inter A B
  rw [PairSets.iff ha hb,show #(A ∩ B) = s-d by omega,direct_test (by omega)]

theorem isolated [Fintype V] [Fintype W] [Nonempty V] [IsEmpty W]
    (F : SimpleGraph (V ⊕ W)) (h : m ≤ s) :
    price F s m = foldPrice F s := by
  apply le_antisymm
  · obtain ⟨Ω,i,e,⟨f⟩⟩ := foldPrice.has F s
    apply limit
    let L : Option (V ⊕ W) → Finset Ω := (Option.elim · univ f.colors)
    refine ⟨_,i,L,e,?_,?_⟩
    · rintro (_|u)
      · exact h.trans ((f.size (.inl (Classical.arbitrary V))).ge.trans (subset_univ _ |> card_le_card))
      exact (f.size u).ge
    rintro (_|(_|w)) (_|(_|z)) <;>
      try first | exact isEmptyElim w | exact isEmptyElim z
    all_goals simp [edge,rel,sole,L]
    exact fun e => f.separate e
  have u := limit (increase (has F s m) 0)
  simpa [flat] using u

theorem empty_cost [Fintype V] [Fintype W] [Nonempty V] [IsEmpty W]
    (F : SimpleGraph (V ⊕ W)) (h : d ≤ s) :
    cost F s d = s+(d+1)/2+foldPrice F s := by
  rw [cost,isolated F (by omega)]

end FracDenom.RootDemand
