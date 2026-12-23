/-
A lower bound for the union of a line of lists in terms of the number of repeated names.
-/
import FracDenom.MajorityOriginal

open Finset SimpleGraph
namespace FracDenom.Majority

open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U V : I → Finset Ω}
variable {i j : I} {t r b : ℕ} {a : Ω}

noncomputable def echoes (U : I → Finset Ω) :=
  univ.filter fun a => ∃ i j, i ≠ j ∧ a ∈ U i ∧ a ∈ U j

theorem echo_mem : a ∈ echoes U ↔ ∃ i j, i ≠ j ∧ a ∈ U i ∧ a ∈ U j := by simp [echoes]

theorem line_budget (h : ∀ i, (U i).card = t) :
    Fintype.card I*t + (echoes U).card ≤
      (univ.biUnion U).card + Fintype.card I*(echoes U).card := by
  let V := fun i => U i \ echoes U
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint V := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨hh,hg⟩ := mem_sdiff.mp hi
    exact hg (echo_mem.mpr ⟨i,j,hn,hh,(mem_sdiff.mp hj).1⟩)
  have hv : univ.biUnion V ⊆ (univ.biUnion U) \ echoes U := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,(mem_sdiff.mp hi).1⟩,(mem_sdiff.mp hi).2⟩
  have he : echoes U ⊆ univ.biUnion U := by
    intro a ha
    obtain ⟨i,_,_,hi,_⟩ := echo_mem.mp ha
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hu := card_le_card hv
  rw [card_biUnion hd] at hu
  have hk (i) : t ≤ (V i).card + (echoes U).card := by
    unfold V
    have := le_card_sdiff (t := U i) (s := echoes U)
    rw [h] at this
    omega
  have hb := sum_le_sum (s := univ) (fun i _ => hk i)
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib] at hb
  have := card_sdiff_add_card_eq_card he
  omega

end FracDenom.Majority
