/-
A triangle with two leaves tests the part of an intersection outside a third list.
-/
import FracDenom.AmplifierLists

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}

def Test (A B U R S : State Ω s) : Prop :=
  apart U R ∧ apart U S ∧ apart R S ∧ apart A R ∧ apart B S

def Fault (A B U : State Ω s) (d : ℕ) := #((A.val ∩ B.val) \ U.val) ≤ d

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem triangle_iff (u : apart A B) (Z : State Ω s) :
    #(Z.val \ (A.val ∪ B.val)) ≤ d ↔ ∃ P, apart A P ∧ apart B P ∧ apart Z P := by
  refine ⟨fun e => ?_,?_⟩
  · have h := card_sdiff_add_card Z.val (A.val ∪ B.val)
    rw [card_union_of_disjoint u,A.property,B.property] at h
    obtain ⟨P,w⟩ := avoid l (show #(Z.val ∪ (A.val ∪ B.val)) ≤ 2*s+d by omega)
    obtain ⟨v,y⟩ := disjoint_union_left.mp w.symm
    exact ⟨P,(disjoint_union_left.mp y).1,(disjoint_union_left.mp y).2,v⟩
  rintro ⟨P,v,w,f⟩
  exact reserve l u v w (sdiff_disjoint.mono_right subset_union_left)
    (sdiff_disjoint.mono_right subset_union_right) (f.mono_left sdiff_subset)

theorem fault_iff (A B U : State Ω s) :
    Fault A B U d ↔ ∃ R S, Test A B U R S := by
  refine ⟨fun h => ?_,?_⟩
  · have i := card_union_le B.val U.val
    rw [B.property,U.property] at i
    obtain ⟨S,z,j⟩ := extend l (sdiff_disjoint :
      Disjoint (A.val \ (B.val ∪ U.val)) (B.val ∪ U.val))
      ((card_le_card sdiff_subset).trans_eq A.property) (by omega)
    obtain ⟨b,u⟩ := disjoint_union_left.mp j.symm
    have v : A.val \ (U.val ∪ S.val) ⊆ (A.val ∩ B.val) \ U.val := by
      intro o ho
      obtain ⟨a,e⟩ := mem_sdiff.mp ho
      have ue : o ∉ U.val := fun i => e (mem_union_left _ i)
      have bs : o ∈ B.val := by
        by_contra m
        exact e (mem_union_right _ (z (mem_sdiff.mpr ⟨a,by simp [m,ue]⟩)))
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,bs⟩,ue⟩
    obtain ⟨R,g,f,t⟩ := (triangle_iff l u A).mp ((card_le_card v).trans h)
    exact ⟨R,S,g,u,f.symm,t,b⟩
  rintro ⟨R,S,g,u,f,t,b⟩
  exact reserve l g u f sdiff_disjoint
    (t.mono_left (sdiff_subset.trans inter_subset_left))
    (b.mono_left (sdiff_subset.trans inter_subset_right))

theorem diamond (X Y : State Ω s) :
    dist X Y ≤ d ↔ ∃ P Q, apart P Q ∧ apart X P ∧ apart X Q ∧ apart Y P ∧ apart Y Q := by
  constructor
  · intro h
    obtain ⟨e,a,b⟩ := Switch.spine l X.property Y.property h
    exact ⟨⟨e.p,e.left⟩,⟨e.q,e.right⟩,e.sep,a.1,a.2,b⟩
  rintro ⟨P,Q,u,v,w,r,t⟩
  exact reserve l u (Disjoint.symm r) (Disjoint.symm t)
    (v.mono_left sdiff_subset) (w.mono_left sdiff_subset) sdiff_disjoint

end FracDenom.Amplifier
