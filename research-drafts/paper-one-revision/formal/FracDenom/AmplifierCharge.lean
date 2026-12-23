/-
Two tests read a pair of copies of one end. The copies can disagree.
-/
import FracDenom.AmplifierIntersection

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}

def Pass (B Z H P : State Ω s) : Prop :=
  apart B H ∧ apart B P ∧ apart H P ∧ apart Z P

def Step (A B C Z U R S H P T V : State Ω s) : Prop :=
  Test A B U R S ∧ Pass C Z H P ∧ Test H Z U T V

theorem left (h : Fault A B U d) : dist U A ≤ dist A B + d := by
  have v : A.val \ U.val ⊆ A.val \ B.val ∪ ((A.val ∩ B.val) \ U.val) := by
    intro o ho
    simp only [mem_sdiff,mem_inter,mem_union] at *
    tauto
  rw [swap]
  exact (card_le_card v).trans ((card_union_le ..).trans (Nat.add_le_add_left h _))

theorem combine (v : #(Z.val \ (B.val ∪ H.val)) ≤ d) (w : Fault H Z U d) :
    #((Z.val \ B.val) \ U.val) ≤ 2*d := by
  have y : (Z.val \ B.val) \ U.val ⊆
      (Z.val \ (B.val ∪ H.val)) ∪ ((H.val ∩ Z.val) \ U.val) := by
    intro o ho
    simp only [mem_sdiff,mem_inter,mem_union] at *
    tauto
  rw [two_mul]
  exact (card_le_card y).trans ((card_union_le ..).trans (Nat.add_le_add v w))

theorem sum (u : Fault A B U d) (v : #((Z.val \ C.val) \ U.val) ≤ 2*d) :
    dist A Z ≤ dist A B + dist A C + 3*d := by
  have i : Z.val \ A.val ⊆
      (U.val \ A.val) ∪ (C.val \ A.val) ∪ ((Z.val \ C.val) \ U.val) := by
    intro o ho
    simp only [mem_sdiff,mem_union] at *
    tauto
  rw [swap]
  have k := (card_le_card i).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (left u) (le_refl (dist C A)))) v))
  rw [swap C A] at k
  exact k.trans (by omega)

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem charge (w : Step A B C Z U R S H P T V) :
    dist A Z ≤ dist A B + dist A C + 3*d := by
  obtain ⟨u,⟨f,g,h,i⟩,v⟩ := w
  exact sum ((fault_iff l ..).mpr ⟨R,S,u⟩)
    (combine ((triangle_iff l f Z).mpr ⟨P,g,h,i⟩) ((fault_iff l ..).mpr ⟨T,V,v⟩))

theorem route (w : #((Z.val \ B.val) \ U.val) ≤ 2*d) :
    ∃ H P, Pass B Z H P ∧ Fault H Z U d := by
  obtain ⟨E,-,be,ce⟩ := trim ((Z.val \ B.val) \ U.val) d
  have i : #E ≤ d := by omega
  have k : #((Z.val \ B.val) \ E) ≤ s :=
    (card_le_card (sdiff_subset.trans sdiff_subset)).trans_eq Z.property
  have j := (card_union_le B.val E).trans (show #B.val + #E ≤ 2*s+d by rw [B.property]; omega)
  obtain ⟨H,y,m⟩ := extend l (disjoint_union_right.mpr
    ⟨sdiff_disjoint.mono_left sdiff_subset,sdiff_disjoint⟩) k j
  obtain ⟨b,g⟩ := disjoint_union_left.mp m.symm
  have c : Z.val \ (B.val ∪ H.val) ⊆ E := by
    intro o ho
    obtain ⟨z,p⟩ := mem_sdiff.mp ho
    by_contra h
    have a : o ∈ Z.val \ B.val := mem_sdiff.mpr
      ⟨z,fun e => p (mem_union_left _ e)⟩
    exact p (mem_union_right _ (y (mem_sdiff.mpr ⟨a,h⟩)))
  have e : (H.val ∩ Z.val) \ U.val ⊆ ((Z.val \ B.val) \ U.val) \ E := by
    intro o ho
    obtain ⟨t,v⟩ := mem_sdiff.mp ho
    obtain ⟨r,z⟩ := mem_inter.mp t
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨z,fun a => disjoint_left.mp b a r⟩,v⟩,fun a => disjoint_left.mp g a r⟩
  obtain ⟨P,h,r,t⟩ := (triangle_iff l (A := B) (B := H) b Z).mp ((card_le_card c).trans i)
  exact ⟨H,P,⟨b,h,r,t⟩,(card_le_card e).trans ce⟩

end FracDenom.Amplifier
