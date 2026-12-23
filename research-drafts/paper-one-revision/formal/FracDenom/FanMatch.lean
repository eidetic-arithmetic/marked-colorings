/-
Preserve the distance to one list while moving a prescribed
distance towards another list or away from it.
-/
import FracDenom.FanCore

open Finset
namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [DecidableEq Ω] {k m a : ℕ}

theorem matched (X S T : Finset Ω) (s : a ≤ #S) (t : a ≤ #T)
    (l : a + #(X ∩ S) ≤ #S + #(X ∩ T)) (r : a + #(X ∩ T) ≤ #T + #(X ∩ S)) :
    ∃ R ⊆ S, ∃ P ⊆ T, #R = a ∧ #P = a ∧ #(X ∩ R) = #(X ∩ P) := by
  let i := max (a + #(X ∩ S) - #S) (a + #(X ∩ T) - #T)
  have := card_le_card (inter_subset_right (s₁ := X) (s₂ := S))
  have := card_le_card (inter_subset_right (s₁ := X) (s₂ := T))
  obtain ⟨R,u,b,e⟩ := take_in (S := S) (A := X) (a := i) (b := a)
    (by unfold i; omega) (by unfold i; omega) (by unfold i; omega)
  obtain ⟨P,v,c,f⟩ := take_in (S := T) (A := X) (a := i) (b := a)
    (by unfold i; omega) (by unfold i; omega) (by unfold i; omega)
  exact ⟨R,u,P,v,b,c,e.trans f.symm⟩

theorem shorten (P Q R : State Ω k) (s : gap P Q ≤ gap Q R)
    (t : gap P R ≤ gap Q R) (e : 2*gap P Q ≤ gap Q R + gap P R) :
    ∃ W, gap P W = gap P Q ∧ gap Q W = gap P Q ∧ gap Q R = gap Q W + gap R W := by
  have i := remove P.val Q.val (Q.val ∩ R.val) inter_subset_left
  have j := remove P.val R.val (Q.val ∩ R.val) inter_subset_right
  rw [show Q.val \ (Q.val ∩ R.val) = Q.val \ R.val by ext; simp,← meet] at i
  rw [show R.val \ (Q.val ∩ R.val) = R.val \ Q.val by ext; simp,← meet] at j
  have := gap_add P Q
  have := gap_add P R
  obtain ⟨S,u,T,v,a,b,g⟩ := matched (a := gap P Q) P.val (Q.val \ R.val) (R.val \ Q.val)
    (by rwa [gap_count]) (by rwa [gap_count,gap_comm R Q])
    (by rw [gap_count]; omega) (by rw [gap_count,gap_comm R Q]; omega)
  obtain ⟨W,c,d⟩ := deal (A := Q) (u.trans sdiff_subset) (diff_left v) a b
  have h := c.tally P
  have := gap_add P W
  exact ⟨W,by omega,d,(between_iff ..).mp (c.back u v)⟩

theorem lengthen [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (P Q R : State Ω k) (s : gap Q R ≤ gap P R)
    (t : gap P Q + gap Q R ≤ k) (e : 2*gap P Q + gap P R + gap Q R ≤ 8*m) :
    ∃ W, gap P W = gap P Q ∧ gap Q W = gap P Q ∧ gap R W = gap Q R + gap Q W := by
  have i := remove P.val univ (R.val ∪ Q.val) (subset_univ _)
  rw [inter_univ,P.property,inter_union_distrib_left] at i
  have j := card_union_add_card_inter (P.val ∩ R.val) (P.val ∩ Q.val)
  rw [inter_assoc,inter_left_comm R.val,← inter_assoc P.val P.val,inter_eq_left.mpr (Subset.refl P.val),
    inter_comm R.val Q.val,← meet,← meet] at j
  have f := card_union_add_card_inter R.val Q.val
  rw [R.property,Q.property,← meet,meet_comm] at f
  have := gap_add P Q
  have := gap_add P R
  have := gap_add Q R
  obtain ⟨S,u,T,v,a,b,g⟩ := matched (a := gap P Q) P.val (Q.val ∩ R.val)
    (univ \ (R.val ∪ Q.val)) (by rw [← meet]; omega)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
    (by rw [← meet]; omega) (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  obtain ⟨W,c,d⟩ := deal (A := Q) (u.trans inter_subset_left)
    (disjoint_union_left.mp (diff_left v)).2 a b
  have h := c.tally P
  have := gap_add P W
  have y := (between_iff ..).mp (c.forward u v)
  rw [gap_comm W Q,gap_comm R Q] at y
  exact ⟨W,by omega,d,y⟩

end FracDenom.Fan
