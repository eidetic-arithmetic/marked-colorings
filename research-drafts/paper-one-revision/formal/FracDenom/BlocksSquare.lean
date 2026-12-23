/-
The two charges of a square with a bounded number of spare names.
-/
import FracDenom.MedianArray

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}

structure Room (I Ω : Type) [Fintype I] [Fintype Ω] (t d : ℕ) : Prop where
  wide : d+2 < Fintype.card I
  size : Fintype.card Ω = Fintype.card I*t+d

structure Square (t d : ℕ) (F : I → I → Finset Ω) where
  room : Room I Ω t d
  grid : Grid t F
  R : I → Finset Ω
  C : I → Finset Ω
  r : ℕ
  b : ℕ
  rows : ∀ i, r ≤ (R i).card
  cols : ∀ j, b ≤ (C j).card
  split : r+b=t
  cover : ∀ i j, F i j ⊆ R i ∪ C j
  apart : ∀ i j, Disjoint (R i) (C j)
  rdis : ∀ {i j}, i ≠ j → Disjoint (R i) (R j)
  cdis : ∀ {i j}, i ≠ j → Disjoint (C i) (C j)
  total : (∑ i, (R i).card) + ∑ j, (C j).card = Fintype.card Ω

def Square.turn (p : Square t d F) : Square t d (fun i j => F j i) where
  room := p.room
  grid := ⟨fun i j => p.grid.size j i,fun h k => p.grid.apart k h⟩
  R := p.C
  C := p.R
  r := p.b
  b := p.r
  rows := p.cols
  cols := p.rows
  split := (add_comm _ _).trans p.split
  cover i j := by rw [union_comm]; exact p.cover j i
  apart i j := (p.apart j i).symm
  rdis := p.cdis
  cdis := p.rdis
  total := (add_comm _ _).trans p.total

theorem arrange (w : Room I Ω t d) (h : Grid t F) : Nonempty (Square t d F) := by
  classical
  have hw := w.wide
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  choose v hv using h.assign
  let B (z : I ⊕ I) := univ.filter (fun a => v a = z)
  let R i := B (.inl i)
  let C j := B (.inr j)
  have distinct {x y : I ⊕ I} (e : x ≠ y) : Disjoint (B x) (B y) :=
    disjoint_left.mpr fun a ha hb => e ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have cover (i j) : F i j ⊆ R i ∪ C j := by
    intro a ha
    simpa [R,C,B] using hv a i j ha
  have tot : (∑ i, (R i).card) + ∑ j, (C j).card = Fintype.card Ω := by
    have hu := card_eq_sum_card_fiberwise (s := univ) (f := v) (t := univ) (fun _ _ => mem_univ _)
    rw [Fintype.sum_sum_type] at hu
    exact hu.symm.trans card_univ
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun i => (R i).card) univ_nonempty
  obtain ⟨y,_,hy⟩ := exists_min_image univ (fun j => (C j).card) univ_nonempty
  refine ⟨⟨w,h,R,C,_,_,fun i => hx i (mem_univ _),fun j => hy j (mem_univ _),?_,cover,
    fun i j => distinct (by simp),fun e => distinct (mt Sum.inl.inj e),
    fun e => distinct (mt Sum.inr.inj e),tot⟩⟩
  have hu := card_le_card (cover x y)
  rw [h.size,card_union_of_disjoint (distinct (show Sum.inl x ≠ (Sum.inr y : I ⊕ I) by simp))] at hu
  change t ≤ (R x).card + (C y).card at hu
  have hr : (∑ _i : I, (R x).card) ≤ ∑ i, (R i).card := sum_le_sum hx
  have hc : (∑ _j : I, (C y).card) ≤ ∑ j, (C j).card := sum_le_sum hy
  have ht := add_le_add hr hc
  rw [sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,← mul_add,tot,w.size] at ht
  by_contra he
  have hf := Nat.mul_le_mul_left (Fintype.card I)
    (show t+1 ≤ (R x).card + (C y).card by omega)
  rw [mul_add,mul_one] at hf
  omega

end FracDenom.Blocks
