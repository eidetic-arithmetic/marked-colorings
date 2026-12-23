/-
Exact capacity of the planar eight-vertex splitter when both outer tips carry the same list.
-/
import FracDenom.AmplifierUnit

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}
variable {E J : State Ω s}

def Fork (A B C D E J U V : State Ω s) : Prop :=
  apart A B ∧ apart A C ∧ apart B C ∧ apart A D ∧ apart A E ∧ apart D E ∧
  apart D J ∧ apart E J ∧ apart B D ∧ apart E U ∧ apart C U ∧ apart B V ∧ apart C V

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem tip (i : apart D E) (j : apart D J) (k : apart E J)
    (g : apart E U) (f : apart C U) (w : dist D C ≤ d) : dist U J ≤ 2*d := by
  have e : U.val \ J.val ⊆ (D.val \ C.val) ∪ (U.val \ (D.val ∪ E.val ∪ J.val)) := by
    intro o ho
    have v : o ∉ E.val := fun e => disjoint_left.mp g e (mem_sdiff.mp ho).1
    have u : o ∉ C.val := fun e => disjoint_left.mp f e (mem_sdiff.mp ho).1
    simp only [mem_sdiff,mem_union] at *
    tauto
  have r : #(U.val \ (D.val ∪ E.val ∪ J.val)) ≤ d :=
    reserve l i j k (sdiff_disjoint.mono_right (subset_union_left.trans subset_union_left))
      (sdiff_disjoint.mono_right (subset_union_right.trans subset_union_left))
      (sdiff_disjoint.mono_right subset_union_right)
  rw [two_mul]
  exact (card_le_card e).trans ((card_union_le ..).trans (Nat.add_le_add w r))

theorem spread (h : Fork A B C D E J U V) : dist U J ≤ 2*d ∧ dist U V ≤ 2*d := by
  obtain ⟨a,b,c,f,g,i,j,k,m,t,u,v,w⟩ := h
  exact ⟨tip l i j k t u ((diamond l ..).mpr
    ⟨A,B,a,sym _ _ f,sym _ _ m,sym _ _ b,sym _ _ c⟩),
    tip l c v w u t ((diamond l ..).mpr ⟨A,D,f,sym _ _ a,m,sym _ _ g,sym _ _ i⟩)⟩

theorem split (h : dist U A ≤ 2*d) : ∃ B C D E, Fork A B C D E A U A := by
  change #(U.val \ A.val) ≤ _ at h
  obtain ⟨F,i,e,r⟩ := trim (U.val \ A.val) d
  let W := (U.val \ A.val) \ F
  have v : #F ≤ d := by omega
  have j : #W ≤ d := r
  have k : #(U.val \ A.val) ≤ s := (card_le_card sdiff_subset).trans_eq U.property
  have w : #(A.val ∪ W) ≤ 2*s+d :=
    (card_union_le _ _).trans (by rw [A.property]; omega)
  obtain ⟨B,p,x⟩ := extend l (F := F) (K := A.val ∪ W) (disjoint_union_right.mpr
    ⟨sdiff_disjoint.mono_left i,sdiff_disjoint.symm⟩) ((card_le_card i).trans k) w
  obtain ⟨a,y⟩ := disjoint_union_left.mp x.symm
  obtain ⟨D,o,z⟩ := extend l (F := W) (K := A.val ∪ B.val) (disjoint_union_right.mpr
    ⟨sdiff_disjoint.mono_left sdiff_subset,y⟩) ((card_le_card sdiff_subset).trans k)
    ((card_union_le _ _).trans (by rw [A.property,B.property]; omega))
  obtain ⟨g,f⟩ := disjoint_union_left.mp z.symm
  have t : U.val \ (A.val ∪ B.val) ⊆ W := by
    intro m u
    simp only [W,mem_sdiff,mem_union] at *
    exact ⟨⟨u.1,fun h => u.2 (Or.inl h)⟩,fun h => u.2 (Or.inr (p h))⟩
  have t' : U.val \ (A.val ∪ D.val) ⊆ F := by
    intro m u
    obtain ⟨q,ha⟩ := mem_sdiff.mp u
    by_contra hm
    exact ha (mem_union_right _ (o (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨q,fun c => ha (mem_union_left _ c)⟩,hm⟩)))
  obtain ⟨C,b,c,n⟩ := (triangle_iff l (A := A) (B := B) a U).mp ((card_le_card t).trans j)
  obtain ⟨E,m,h,k⟩ := (triangle_iff l (A := A) (B := D) g U).mp ((card_le_card t').trans v)
  exact ⟨B,C,D,E,a,b,c,g,m,h,g.symm,sym _ _ m,f,sym _ _ k,sym _ _ n,a.symm,sym _ _ b⟩

end FracDenom.Amplifier
