/-
Move an anchor towards both lists or away from both, keeping
the difference of distances. No containment of names is needed.
-/
import FracDenom.FanJoin

open Finset
namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [DecidableEq Ω] {k m x p : ℕ} {X A B : State Ω k}

theorem inwards (u : gap A B ≤ 2*m) (v : 2*m ≤ gap X A) :
    ∃ H, gap X A = gap X H + gap A H ∧ gap X B = gap X H + gap B H ∧
      gap H A = 2*m := by
  have i := card_sdiff_add_card_inter (X.val \ A.val) B.val
  have j := card_le_card
    (show (X.val \ A.val) ∩ B.val ⊆ B.val \ A.val from fun z g =>
      mem_sdiff.mpr ⟨(mem_inter.mp g).2,(mem_sdiff.mp (mem_inter.mp g).1).2⟩)
  rw [gap_count] at i
  rw [gap_count,gap_comm B A] at j
  have a := card_sdiff_add_card_inter (A.val ∩ B.val) X.val
  have b := card_le_card
    (show (A.val ∩ B.val) ∩ X.val ⊆ X.val ∩ A.val by
      rw [inter_comm (A.val ∩ B.val)]; exact inter_subset_inter (Subset.refl _) inter_subset_left)
  rw [← meet] at a b
  have := gap_add X A
  have := gap_add A B
  obtain ⟨R,r,y⟩ := exists_subset_card_eq (show gap X A-2*m ≤ #((X.val \ A.val) \ B.val)
    by omega)
  obtain ⟨P,q,w⟩ := exists_subset_card_eq (show gap X A-2*m ≤ #((A.val ∩ B.val) \ X.val)
    by omega)
  obtain ⟨H,c,d⟩ := deal (A := X) (r.trans (sdiff_subset.trans sdiff_subset)) (diff_left q) y w
  have f := (between_iff ..).mp (c.back (r.trans sdiff_subset)
    (q.trans (sdiff_subset_sdiff_left _ inter_subset_left)))
  have g := (between_iff ..).mp (c.back (r.trans (sdiff_subset_sdiff_left _ sdiff_subset))
    (q.trans (sdiff_subset_sdiff_left _ inter_subset_right)))
  exact ⟨H,f,g,by rw [gap_comm]; omega⟩

theorem outwards [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (t : gap A B = p+x) (e : gap X A = gap X B+x)
    (j : p ≤ m) (v : gap X A ≤ 2*m) :
    ∃ K, gap A K = gap A X + gap K X ∧ gap B K = gap B X + gap K X ∧ gap K A = 2*m := by
  have r := net X A B
  have u := card_le_card (inter_subset_right (s₁ := X.val) (s₂ := B.val \ A.val))
  rw [gap_count,gap_comm B A] at u
  have q := remove X.val A.val (A.val ∩ B.val) inter_subset_left
  rw [show A.val \ (A.val ∩ B.val) = A.val \ B.val by ext; simp,← meet] at q
  have a := card_union_add_card_inter X.val A.val
  rw [X.property,A.property,← meet] at a
  have b := card_union_add_card_inter (X.val ∪ A.val) B.val
  rw [B.property] at b
  have c := card_le_card
    (inter_subset_inter subset_union_right (Subset.refl B.val) :
      A.val ∩ B.val ⊆ (X.val ∪ A.val) ∩ B.val)
  rw [← meet] at c
  have := gap_add X A
  have := gap_add A B
  obtain ⟨R,f,y⟩ := exists_subset_card_eq (show 2*m-gap X A ≤ #(X.val ∩ (A.val ∩ B.val))
    by omega)
  obtain ⟨P,l,w⟩ := exists_subset_card_eq
    (show 2*m-gap X A ≤ #(univ \ (X.val ∪ A.val ∪ B.val)) by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have z := disjoint_union_left.mp (disjoint_union_left.mp (diff_left l)).1
  obtain ⟨K,g,o⟩ := deal (A := X) (f.trans inter_subset_left) z.1 y w
  have g₁ := (between_iff ..).mp (g.forward
    (f.trans (inter_subset_inter (Subset.refl _) inter_subset_left)) (by
      rw [union_comm A.val]; exact l.trans (sdiff_subset_sdiff_right _ subset_union_left)))
  have g₂ := (between_iff ..).mp (g.forward
    (f.trans (inter_subset_inter (Subset.refl _) inter_subset_right))
    (l.trans (sdiff_subset_sdiff_right _ (union_subset subset_union_right
      (subset_union_left.trans subset_union_left)))))
  rw [gap_comm A X,gap_comm K X] at g₁
  rw [gap_comm B X,gap_comm K X] at g₂
  exact ⟨K,by rwa [gap_comm A X,gap_comm K X],by rwa [gap_comm B X,gap_comm K X],
    by rw [gap_comm]; omega⟩

end FracDenom.Fan
