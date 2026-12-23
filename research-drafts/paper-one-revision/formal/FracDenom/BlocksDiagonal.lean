/-
One index is normal for all three squares. At this index the column names are pairwise disjoint.
-/
import FracDenom.BlocksCube

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

variable (q : Square t d F)

def Square.exceptions : Finset I := bad q.R q.r ∪ bad q.C q.b

theorem Square.bound : q.exceptions.card ≤ d :=
  (card_union_le _ _).trans q.bad_total

theorem Square.diag {i : I} (h : i ∉ q.exceptions) :
    F i i = q.R i ∪ q.C i :=
  q.full (fun e => h (mem_union_left _ e)) (fun e => h (mem_union_right _ e))

theorem Square.charge {i : I} (h : i ∉ q.exceptions) :
    (q.C i).card = q.b :=
  normal (fun e => h (mem_union_right _ e))

theorem Square.skip (i j : I) :
    ∃ k, k ∉ q.exceptions ∧ k ≠ i ∧ k ≠ j := by
  have hu := q.bound
  have hw := q.room.wide
  have hh := card_insert_le i (insert j q.exceptions)
  have hk := card_insert_le j q.exceptions
  obtain ⟨x,hx⟩ := card_pos.mp (many_off (X := insert i (insert j q.exceptions))
    (u := 1) (by omega) rfl)
  simp only [mem_sdiff,mem_univ,mem_insert,true_and,not_or] at hx
  exact ⟨x,hx.2.2,hx.1,hx.2.1⟩

theorem Square.cross {i j : I} (hi : i ∉ q.exceptions) (hj : j ∉ q.exceptions) :
    F i j = q.R i ∪ q.C j :=
  q.full (fun e => hi (mem_union_left _ e)) (fun e => hj (mem_union_right _ e))

variable (p : Cube t d W)

theorem Cube.index (high : 3*d < Fintype.card I) :
    ∃ i, i ∉ p.face.exceptions ∧ i ∉ p.rot.face.exceptions ∧ i ∉ p.rot.rot.face.exceptions := by
  have h := card_union_le p.face.exceptions p.rot.face.exceptions
  have k := card_union_le (p.face.exceptions ∪ p.rot.face.exceptions) p.rot.rot.face.exceptions
  have := p.face.bound
  have := p.rot.face.bound
  have := p.rot.rot.face.bound
  obtain ⟨i,hi⟩ := card_pos.mp (many_off
    (X := (p.face.exceptions ∪ p.rot.face.exceptions) ∪ p.rot.rot.face.exceptions)
    (u := 1) (by omega) rfl)
  simp only [mem_sdiff,mem_univ,mem_union,true_and,not_or] at hi
  exact ⟨i,hi.1.1,hi.1.2,hi.2⟩

theorem Cube.distinct {i : I} (hx : i ∉ p.face.exceptions) (hy : i ∉ p.rot.face.exceptions) :
    Disjoint (p.face.C i) (p.rot.face.C i) := by
  obtain ⟨j,hj,hji,-⟩ := p.face.skip i i
  obtain ⟨k,hk,hki,hkj⟩ := p.rot.face.skip i j
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hu : a ∈ W i j j := by rw [p.face.cross hj hx]; exact mem_union_right _ ha
  have hv : a ∈ W k i k := by rw [p.rot.face.cross hk hy]; exact mem_union_right _ hb
  exact disjoint_left.mp (p.apart hki.symm hji hkj.symm) hu hv

end FracDenom.Blocks
