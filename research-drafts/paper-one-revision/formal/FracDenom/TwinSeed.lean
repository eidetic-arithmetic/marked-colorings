/-
Complete two prescribed lists to the initial triple of the chain.
-/
import FracDenom.TwinChain

open Finset
namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m x y : ℕ} {X T : State Ω k}

theorem seed (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : gap X T = m+x) (s : x+y = m) : ∃ Y, Pool m x y X Y T := by
  have z := meet_le X T
  have e : meet X T = 2*m-x := by unfold gap at h; omega
  have f := card_union_add_card_inter X.val T.val
  rw [X.property,T.property,← meet] at f
  obtain ⟨P,p,u⟩ := exists_subset_card_eq (show m ≤ (X.val ∩ T.val).card by
    rw [← meet]; omega)
  obtain ⟨R,r,v⟩ := exists_subset_card_eq (show x ≤ (T.val \ X.val).card by
    rw [gap_count,gap_comm]; omega)
  obtain ⟨S,t,w⟩ := exists_subset_card_eq
    (show 2*m-x ≤ (univ \ (X.val ∪ T.val)).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have g : Parts X.val T.val P ∅ R S :=
    ⟨p,empty_subset _,r,fun _ i => (mem_sdiff.mp (t i)).2⟩
  obtain ⟨a,b,c,d⟩ := g.tally
  rw [card_empty] at a b
  let Y : State Ω k := ⟨pack P ∅ R S,by omega⟩
  have l : meet X Y = m := by rw [meet,inter_comm]; exact b.trans (by omega)
  refine ⟨Y,by omega,l,?_,h,?_⟩
  · have t : X.val ∩ Y.val ⊆ T.val := by
      apply inter_eq_left.mp
      apply eq_of_subset_of_card_le inter_subset_left
      rw [← meet,l,inter_comm X.val,inter_assoc]
      exact le_of_eq (u.symm.trans d.symm)
    exact t
  rw [gap,meet,show Y.val = pack P ∅ R S from rfl,c]
  omega

end FracDenom.Twin
