/-
Two auxiliary lists for reading the middle third of the cone.
One puts the two distances in a prescribed range. The next
takes the complement of a short distance in 3m.
-/
import FracDenom.FanSectors

open Finset
namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [DecidableEq Ω] {k m x y : ℕ} {X Y T W : State Ω k}

theorem bridge (hk : k = 3*m) (d : apart X Y)
    (p : meet X T = m+x) (q : meet Y T = m+y) (h : x+y ≤ m) :
    ∃ W, W.val ⊆ X.val ∪ Y.val ∧ meet X W = m ∧ meet Y W = 2*m ∧
      gap Y T = gap Y W + gap T W := by
  obtain ⟨P,g,a⟩ := exists_subset_card_eq (show m ≤ #(X.val ∩ T.val) by rw [← meet]; omega)
  obtain ⟨Q,u,v,b⟩ := exists_subsuperset_card_eq (inter_subset_left (s₁ := Y.val) (s₂ := T.val))
    (show #(Y.val ∩ T.val) ≤ 2*m by rw [← meet]; omega) (by rw [Y.property]; omega)
  have r := g.trans inter_subset_left
  have s := (d.mono_left r).mono_right v
  let W : State Ω k := ⟨P ∪ Q,by rw [card_union_of_disjoint s]; omega⟩
  have l : Between Y T W := ⟨u.trans subset_union_right,
    union_subset (g.trans (inter_subset_right.trans subset_union_right)) (v.trans subset_union_left)⟩
  refine ⟨W,union_subset_union r v,?_,?_,(between_iff ..).mp l⟩
  · change #(X.val ∩ (P ∪ Q)) = _
    rw [inter_union_distrib_left,inter_eq_right.mpr r,
      disjoint_iff_inter_eq_empty.mp (d.mono_right v),union_empty,a]
  change #(Y.val ∩ (P ∪ Q)) = _
  rw [inter_union_distrib_left,inter_eq_right.mpr v,
    disjoint_iff_inter_eq_empty.mp (d.symm.mono_right r),empty_union,b]

theorem flip [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (g : meet X W = m) (t : gap T W ≤ m) :
    ∃ D, apart W D ∧ T.val ⊆ W.val ∪ D.val ∧ meet X D = m := by
  let R := T.val \ W.val
  let S := (univ \ W.val) \ R
  have r : R ⊆ univ \ W.val := sdiff_subset_sdiff_left _ (subset_univ _)
  have c : #R = gap T W := gap_count ..
  have i := remove X.val (univ \ W.val) R r
  rw [show X.val ∩ (univ \ W.val) = X.val \ W.val by ext; simp,gap_count] at i
  have b := gap_add X W
  have j := card_le_card (inter_subset_right (s₁ := X.val) (s₂ := R))
  have a := card_sdiff_add_card_eq_card r
  rw [outside hn hk] at a
  obtain ⟨P,f,u,v⟩ := take_in (S := S) (A := X.val) (a := m-#(X.val ∩ R))
    (b := k-#R) (by omega) (by unfold S; omega) (by unfold S; omega)
  have l := diff_left f
  let D : State Ω k := ⟨R ∪ P,by rw [card_union_of_disjoint l]; omega⟩
  refine ⟨D,diff_left (union_subset r (f.trans sdiff_subset)),?_,?_⟩
  · intro z e
    by_cases h : z ∈ W.val
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨e,h⟩))
  change #(X.val ∩ (R ∪ P)) = _
  rw [join_count _ l,v]
  omega

end FracDenom.Fan
