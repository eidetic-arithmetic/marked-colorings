/-
Exchange equally many symbols, with exact accounting for all
the other lists in the triangle.
-/
import FracDenom.WideInside

open Finset
namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k t : ℕ} {A B C X : State Ω k}
    {P R : Finset Ω}

structure Deal (A B : State Ω k) (R P : Finset Ω) : Prop where
  old : R ⊆ A.val
  fresh : Disjoint A.val P
  kept : B.val = (A.val \ R) ∪ P

theorem deal (a : R ⊆ A.val) (b : Disjoint A.val P) (c : R.card = t)
    (d : P.card = t) : ∃ B, Deal A B R P ∧ gap A B = t := by
  have s := card_sdiff_add_card_eq_card a
  rw [A.property] at s
  let B : State Ω k := ⟨(A.val \ R) ∪ P,by
    rw [card_union_of_disjoint (b.mono_left sdiff_subset)]; omega⟩
  have u : A.val \ B.val = R := by
    ext i
    have f : i ∈ R → i ∈ A.val := fun h => a h
    have v : i ∈ A.val → i ∉ P := fun h => disjoint_left.mp b h
    simp only [B,mem_union,mem_sdiff]
    tauto
  exact ⟨B,⟨a,b,rfl⟩,by rw [← gap_count,u,c]⟩

theorem Deal.tally (e : Deal A B R P) (X : State Ω k) :
    meet X B + (X.val ∩ R).card = meet X A + (X.val ∩ P).card := by
  rw [meet,e.kept,join_count _ (e.fresh.mono_left sdiff_subset),meet]
  have := remove X.val A.val R e.old
  omega

theorem Deal.forward [Fintype Ω] (e : Deal A B R P) (u : R ⊆ A.val ∩ C.val)
    (v : P ⊆ univ \ (C.val ∪ A.val)) :
    Between C B A := by
  constructor
  · intro i g
    obtain ⟨a,b⟩ := mem_inter.mp g
    rw [e.kept] at b
    rcases mem_union.mp b with w|w
    · exact (mem_sdiff.mp w).1
    exact ((mem_sdiff.mp (v w)).2 (mem_union_left _ a)).elim
  intro i g
  by_cases f : i ∈ C.val
  · exact mem_union_left _ f
  rw [e.kept]
  exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr
    ⟨g,fun a => f (mem_inter.mp (u a)).2⟩))

theorem Deal.back (e : Deal A B R P) (u : R ⊆ A.val \ C.val)
    (v : P ⊆ C.val \ A.val) : Between A C B := by
  constructor
  · intro i h
    obtain ⟨a,b⟩ := mem_inter.mp h
    rw [e.kept]
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun f => (mem_sdiff.mp (u f)).2 b⟩)
  rw [e.kept]
  exact union_subset_union sdiff_subset (v.trans sdiff_subset)

theorem Deal.grow (e : Deal A B R P) (u : Disjoint X.val R) :
    X.val ∩ A.val ⊆ X.val ∩ B.val := by
  intro i g
  obtain ⟨x,t⟩ := mem_inter.mp g
  rw [e.kept]
  exact mem_inter.mpr ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨t,disjoint_left.mp u x⟩)⟩

theorem Deal.shrink (e : Deal A B R P) (v : Disjoint X.val P) :
    X.val ∩ B.val ⊆ X.val ∩ A.val := by
  rw [e.kept,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp v,union_empty]
  exact inter_subset_inter (Subset.refl _) sdiff_subset

end FracDenom.Coins
