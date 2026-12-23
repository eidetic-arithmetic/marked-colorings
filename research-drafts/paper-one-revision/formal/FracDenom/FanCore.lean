/-
A common block for three lists at distances through 2m.
Move two of the lists by the same number of fresh names
from the third. This lowers all three distances together.
-/
import FracDenom.CoinEqual
import FracDenom.CoinMode

open Finset
namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [DecidableEq Ω] {k m : ℕ} {A B C D : State Ω k}

theorem shift (h : Between A B D) (i : gap A D = m) {P : Finset Ω}
    (a : Disjoint (A.val ∪ B.val) P) (c : C.val = (A.val ∩ B.val) ∪ P) (e : m ≤ #P) :
    ∃ E, Between C B E ∧ Between C D E ∧ gap C E = m := by
  obtain ⟨R,r,s⟩ := exists_subset_card_eq e
  have b : Disjoint D.val P := a.mono_left h.2
  have t : Disjoint B.val P := (disjoint_union_left.mp a).2
  have u : D.val \ A.val ⊆ B.val \ C.val := by
    intro z f
    obtain ⟨x,y⟩ := mem_sdiff.mp f
    have w := (mem_union.mp (h.2 x)).resolve_left y
    rw [c]
    exact mem_sdiff.mpr ⟨w,fun g => (mem_union.mp g).elim
      (fun j => y (mem_inter.mp j).1) (disjoint_left.mp t w)⟩
  have q : D.val \ A.val ⊆ D.val \ C.val := fun z g =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp g).1,(mem_sdiff.mp (u g)).2⟩
  have v : R ⊆ C.val := by rw [c]; exact r.trans subset_union_right
  obtain ⟨E,f,g⟩ := deal (A := C) v (diff_left u) s
    (by rw [gap_count,gap_comm,i] : #(D.val \ A.val) = m)
  have j {X : State Ω k} (d : Disjoint X.val P) : R ⊆ C.val \ X.val :=
    fun z y => mem_sdiff.mpr ⟨v y,disjoint_left.mp d.symm (r y)⟩
  exact ⟨E,f.back (j t) u,f.back (j b) q,g⟩

theorem build [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (A B : State Ω k) (h : m ≤ gap A B) (u : gap A B ≤ 2*m) :
    ∃ C D E, gap A C = gap A B ∧ gap B C = gap A B ∧
      gap A B = gap A D + gap B D ∧ gap A D = m ∧ gap A C = gap C D ∧
      gap C B = gap C E + gap B E ∧ gap C D = gap C E + gap D E ∧
      gap C E = m ∧ regular.holds true m B D E := by
  obtain ⟨D,r,i,j⟩ := divide (show gap A B = m+(gap A B-m) by omega)
  have q := card_union_add_card_inter A.val B.val
  rw [A.property,B.property,← meet] at q
  have z := gap_add A B
  obtain ⟨P,f,g⟩ := exists_subset_card_eq (show gap A B ≤ (univ \ (A.val ∪ B.val)).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have a := diff_left f
  let C : State Ω k := ⟨(A.val ∩ B.val) ∪ P,by
    rw [card_union_of_disjoint (a.mono_left (inter_subset_left.trans subset_union_left)),← meet]
    omega⟩
  have d (X : State Ω k) (v : A.val ∩ B.val ⊆ X.val) (t : X.val ⊆ A.val ∪ B.val) :
      gap C X = gap A B := by
    rw [gap_comm C X,gap,gap,meet,meet]
    rw [show C.val = (A.val ∩ B.val) ∪ P from rfl,inter_union_distrib_left,
      inter_eq_right.mpr v,disjoint_iff_inter_eq_empty.mp (a.mono_left t),union_empty]
  have b := d A inter_subset_left subset_union_left
  have c := d B inter_subset_right subset_union_right
  have l := d D r.1 r.2
  obtain ⟨E,v,w,y⟩ := shift (C := C) r i a rfl (by omega)
  have e := (between_iff ..).mp v
  have o := (between_iff ..).mp w
  exact ⟨C,D,E,(gap_comm ..).trans b,(gap_comm ..).trans c,(between_iff ..).mp r,i,
    ((gap_comm ..).trans b).trans l.symm,e,o,y,by omega,by omega,fun _ => by omega⟩

end FracDenom.Fan
