/-
Put all exchanges on the first link inside H and all
exchanges on the second link outside it. The filler choices
use only the original named symbols.
-/
import FracDenom.RouteOrder

open Finset
namespace FracDenom.Exchange
open Excess Halves Balance Petal

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {A B C H : State Ω k}

structure Split (m : ℕ) (A B C H : State Ω k) : Prop where
  outside : A.val \ H.val = C.val \ H.val
  inside : H.val ∩ B.val = H.val ∩ C.val
  count : meet H C = m

omit [Fintype Ω] in
theorem Split.between (h : Split m A B C H) : Between A B C := by
  have eo (i) := Finset.ext_iff.mp h.outside i
  have ei (i) := Finset.ext_iff.mp h.inside i
  constructor <;> intro i t <;> specialize eo i <;> specialize ei i <;>
    simp only [mem_union,mem_inter,mem_sdiff] at * <;> tauto

omit [Fintype Ω] in
theorem Split.counts (h : Split m A B C H) : meet H A = m ∧ meet H B = m := by
  have g := card_sdiff_add_card_inter A.val H.val
  have f := card_sdiff_add_card_inter C.val H.val
  rw [h.outside,A.property,inter_comm] at g
  rw [C.property,inter_comm] at f
  refine ⟨?_,by rw [meet,h.inside]; exact h.count⟩
  have := h.count
  unfold meet at *
  omega

theorem split (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (e : Between A B C) (ha : gap A C ≤ m) (hb : gap B C ≤ 2*m) :
    ∃ H, Split m A B C H := by
  have h : C.val \ A.val ⊆ C.val ∩ B.val := by
    intro i g
    have := e.2 (mem_sdiff.mp g).1
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have j : A.val \ C.val ⊆ univ \ (B.val ∪ C.val) := by
    intro i g
    obtain ⟨ia,ic⟩ := mem_sdiff.mp g
    have ib : i ∉ B.val := fun ib => ic (e.1 (mem_inter.mpr ⟨ia,ib⟩))
    simp [ib,ic]
  have g := card_union_add_card_inter B.val C.val
  rw [B.property,C.property] at g
  have l := card_sdiff_add_card_eq_card (subset_univ (B.val ∪ C.val))
  rw [card_univ] at l
  have v : m ≤ (B.val ∩ C.val).card := by unfold gap meet at hb; omega
  obtain ⟨P,hp,pe,ep⟩ := exists_subsuperset_card_eq h
    (show (C.val \ A.val).card ≤ m by rwa [gap_count,gap_comm])
    (by rw [inter_comm]; omega)
  obtain ⟨Q,hq,qe,eq⟩ := exists_subsuperset_card_eq j
    (show (A.val \ C.val).card ≤ 2*m by rw [gap_count]; omega) (by omega)
  have pc := pe.trans inter_subset_left
  have pb := pe.trans inter_subset_right
  have qc := (disjoint_union_left.mp (diff_left qe)).2
  have qb := (disjoint_union_left.mp (diff_left qe)).1
  have pq := qc.mono_left pc
  let H : State Ω k := ⟨P ∪ Q,by rw [card_union_of_disjoint pq,ep,eq]; omega⟩
  have ec : H.val ∩ C.val = P := by
    rw [inter_comm,show H.val = P ∪ Q from rfl,inter_union_distrib_left,
      inter_eq_right.mpr pc,disjoint_iff_inter_eq_empty.mp qc,union_empty]
  refine ⟨H,?_,?_,by rw [meet,ec,ep]⟩
  · ext i
    have a : i ∈ C.val \ A.val → i ∈ P := fun t => hp t
    have b : i ∈ A.val \ C.val → i ∈ Q := fun t => hq t
    simp only [H,mem_sdiff,mem_union] at a b ⊢
    tauto
  rw [ec,inter_comm,show H.val = P ∪ Q from rfl,inter_union_distrib_left,
    inter_eq_right.mpr pb,disjoint_iff_inter_eq_empty.mp qb,union_empty]

end FracDenom.Exchange
