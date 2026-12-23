/-
In a matched square, charge every free name outside repeated rows to its unique column.
-/
import FracDenom.MajorityStock

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable {σ : Equiv.Perm I} {i j k l : I}

noncomputable def used (M : Finset Ω) (F : Ω → I → I → I → Prop) (σ : Equiv.Perm I) :=
  univ.biUnion fun i => stock M F i (σ i)

noncomputable def extra (M : Finset Ω) (F : Ω → I → I → I → Prop) (σ : Equiv.Perm I) (z : I) :=
  (M \ used M F σ).filter fun a => ∃ i, F a i (σ i) z

theorem excluded (h : a ∈ extra M F σ z) (i : I) : ¬ Repeat (F a) i (σ i) := by
  have hh := mem_sdiff.mp (mem_filter.mp h).1
  exact fun hi => hh.2 (mem_biUnion.mpr ⟨_,mem_univ i,stock_mem.mpr ⟨hh.1,hi⟩⟩)

theorem unique_column (p : freeFamily M F) (h : a ∈ extra M F σ k) (g : a ∈ extra M F σ l) :
    k = l := by
  obtain ⟨ha,i,hi⟩ := mem_filter.mp h
  obtain ⟨-,j,hj⟩ := mem_filter.mp g
  by_contra e
  have he : i = j := by
    rcases (p _ (mem_sdiff.mp ha).1).meet hi hj with r|r|r
    · exact r
    · exact σ.injective r
    exact (e r).elim
  subst j
  exact excluded h _ ⟨_,_,e,hi,hj⟩

theorem total_extra (p : freeFamily M F) (σ : Equiv.Perm I) :
    (∑ i, (stock M F i (σ i)).card) + (∑ k, (extra M F σ k).card) ≤ M.card := by
  have hu : used M F σ ⊆ M := by
    intro a h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (stock_mem.mp hi).1
  have hh : (univ.biUnion (extra M F σ)) ⊆ M \ used M F σ := by
    intro a h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hk).1
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => stock M F i (σ i)) := by
    intro i _ j _ he
    exact Finset.disjoint_left.mpr fun _ h g => he (stock_dis p h g).1
  have hg : (↑(univ : Finset I) : Set I).PairwiseDisjoint (extra M F σ) := by
    intro i _ j _ he
    exact Finset.disjoint_left.mpr fun _ h g => he (unique_column p h g)
  have hk := card_le_card hh
  rw [card_biUnion hg] at hk
  rw [← card_biUnion hd]
  have he := card_sdiff_add_card_eq_card hu
  unfold used at *
  omega

end FracDenom.Majority
