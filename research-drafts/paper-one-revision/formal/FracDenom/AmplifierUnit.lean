/-
One unit of additional distance resets both ends to degree two.
-/
import FracDenom.AmplifierDouble

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}

def Reset (X Y C W D : State Ω s) : Prop :=
  apart Y C ∧ apart Y D ∧ apart C D ∧ apart W D ∧ apart W X

theorem small (v : apart W X) : #(Y.val ∩ W.val) ≤ dist X Y := by
  rw [swap]
  refine card_le_card ?_
  intro a ha
  obtain ⟨i,j⟩ := mem_inter.mp ha
  exact mem_sdiff.mpr ⟨i,fun k => disjoint_left.mp v j k⟩

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem reset_bound (v : Reset X Y C W D) :
    dist C W ≤ dist X Y + d := by
  have b := (triangle_iff l v.1 W).mpr ⟨D,v.2.1,v.2.2.1,v.2.2.2.1⟩
  have hi : W.val \ C.val ⊆ (Y.val ∩ W.val) ∪ (W.val \ (Y.val ∪ C.val)) := by
    intro a h
    simp only [mem_sdiff,mem_union,mem_inter] at *
    tauto
  rw [swap]
  exact (card_le_card hi).trans ((card_union_le ..).trans
    (Nat.add_le_add (small v.2.2.2.2) b))

theorem move (w : dist C W ≤ x+d) :
    ∃ Y, apart Y C ∧ #(Y.val ∩ W.val) ≤ x ∧ #(W.val \ (Y.val ∪ C.val)) ≤ d := by
  rw [swap] at w
  change #(W.val \ C.val) ≤ x+d at w
  obtain ⟨F,i,h,k⟩ := trim (W.val \ C.val) d
  let L := C.val ∪ W.val
  have e : Disjoint F (L \ F) := sdiff_disjoint.symm
  have u : #(L \ F) ≤ 2*s+d := (card_le_card sdiff_subset).trans
    ((card_union_le ..).trans (by rw [C.property,W.property]; omega))
  have le := (card_le_card (i.trans sdiff_subset)).trans_eq W.property
  obtain ⟨Y,b,r⟩ := extend l e le u
  have v (a : Ω) (j : a ∈ Y.val) (p : a ∈ L) : a ∈ F := by
    by_contra hn
    exact disjoint_left.mp r j (mem_sdiff.mpr ⟨p,hn⟩)
  refine ⟨Y,disjoint_left.mpr (fun a y c =>
    (mem_sdiff.mp (i (v a y (mem_union_left _ c)))).2 c),?_,?_⟩
  · apply le_trans _ (show #F ≤ x by omega)
    refine card_le_card ?_
    intro a t
    exact v a (mem_inter.mp t).1 (mem_union_right _ (mem_inter.mp t).2)
  · refine (card_le_card ?_).trans k
    intro a t
    obtain ⟨z,m⟩ := mem_sdiff.mp t
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨z,fun e => m (mem_union_right _ e)⟩,
      fun e => m (mem_union_left _ (b e))⟩

theorem change (w : dist C W ≤ x+d) : ∃ X Y D, dist X Y ≤ x ∧ Reset X Y C W D := by
  obtain ⟨Y,c,i,k⟩ := move l w
  obtain ⟨D,y,a,z⟩ := (triangle_iff l c W).mp k
  obtain ⟨X,h,g,t⟩ := Switch.away Y.property W.property (by omega) (Nat.zero_le _)
  refine ⟨⟨X,h⟩,Y,D,?_,c,y,a,z,?_⟩
  · rw [swap]
    exact t.trans (by omega)
  exact Disjoint.symm (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp g))

theorem plus (C W : State Ω s) (q : ℕ) :
    dist C W ≤ (q+1)*d ↔ ∃ X Y D, dist X Y ≤ q*d ∧ Reset X Y C W D := by
  rw [Nat.succ_mul]
  refine ⟨change l,?_⟩
  rintro ⟨X,Y,D,g,v⟩
  exact (reset_bound l v).trans (Nat.add_le_add_right g _)

end FracDenom.Amplifier
