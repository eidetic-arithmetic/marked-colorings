/-
Elementary list operations in a palette with d spare names above three times the fold.
-/
import FracDenom.SwitchPages
import FracDenom.ExcessLine

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}

def dist (A B : State Ω s) : ℕ := #(A.val \ B.val)

theorem complement (A B : State Ω s) : dist A B + #(A.val ∩ B.val) = s :=
  (card_sdiff_add_card_inter ..).trans A.property

theorem swap (A B : State Ω s) : dist A B = dist B A := by
  have h := complement B A
  rw [inter_comm] at h
  exact Nat.add_right_cancel ((complement ..).trans h.symm)

theorem triangle (A B C : State Ω s) : dist A C ≤ dist A B + dist B C :=
  Switch.Close.chain (show Switch.Close A.val B.val (dist A B) from le_rfl)
    (show Switch.Close B.val C.val (dist B C) from le_rfl)

theorem between (w : x ≤ dist A B) :
    ∃ C, dist A C = x ∧ dist A C + dist C B = dist A B := by
  obtain ⟨C,hc,u,v,_⟩ := Switch.middle (r := x) (t := dist A B-x)
    A.property B.property (by change dist A B ≤ _; omega)
  let D : State Ω s := ⟨C,hc⟩
  change dist A D ≤ x at u
  change dist D B ≤ _ at v
  have := triangle A D B
  exact ⟨D,by omega,by omega⟩

theorem intermediate (h : dist A B ≤ x+y) :
    ∃ C, dist A C ≤ x ∧ dist C B ≤ y := by
  obtain ⟨C,hc,u,v,_⟩ := Switch.middle (r := x) (t := y) A.property B.property h
  exact ⟨⟨C,hc⟩,u,v⟩

theorem trim (K : Finset Ω) (d : ℕ) :
    ∃ E ⊆ K, #E = #K-d ∧ #(K \ E) ≤ d := by
  obtain ⟨E,h,e⟩ := exists_subset_card_eq (Nat.sub_le #K d)
  exact ⟨E,h,e,by rw [card_sdiff_of_subset h]; omega⟩

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem extend (h : Disjoint F K) (i : #F ≤ s) (j : #K ≤ 2*s+d) :
    ∃ A : State Ω s, F ⊆ A.val ∧ Disjoint A.val K := by
  have v := card_sdiff_add_card_eq_card (subset_univ K)
  rw [card_univ,l] at v
  have u : F ⊆ univ \ K := by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => disjoint_left.mp h ha e⟩
  obtain ⟨A,e,q,z⟩ := exists_subsuperset_card_eq u i (show s ≤ #(univ \ K) by omega)
  exact ⟨⟨A,z⟩,e,sdiff_disjoint.mono_left q⟩

theorem contains (h : #K ≤ s) : ∃ A : State Ω s, K ⊆ A.val := by
  obtain ⟨A,u,_⟩ := extend l (disjoint_empty_right K) h (by simp)
  exact ⟨A,u⟩

theorem avoid (h : #K ≤ 2*s+d) : ∃ A : State Ω s, Disjoint A.val K := by
  obtain ⟨A,_,u⟩ := extend l (disjoint_empty_left K) (by simp) h
  exact ⟨A,u⟩

theorem outside (A B : State Ω s) : ∃ C, apart C A ∧ apart C B := by
  obtain ⟨C,u⟩ := avoid l ((card_union_le A.val B.val).trans
    (by rw [A.property,B.property]; omega))
  exact ⟨C,disjoint_union_right.mp u⟩

theorem reserve (u : apart A B) (v : apart A C) (w : apart B C)
    (a : Disjoint F A.val) (b : Disjoint F B.val) (c : Disjoint F C.val) : #F ≤ d := by
  have h : Disjoint F (A.val ∪ B.val ∪ C.val) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨a,b⟩,c⟩
  have i := card_le_univ (F ∪ (A.val ∪ B.val ∪ C.val))
  rw [card_union_of_disjoint h,card_union_of_disjoint (disjoint_union_left.mpr ⟨v,w⟩),
    card_union_of_disjoint u,A.property,B.property,C.property,l] at i
  omega

end FracDenom.Amplifier
