/-
In a cover with one incidence to spare, there is no pair with two shared points.
-/
import FracDenom.MajorityBound

open Finset SimpleGraph
namespace FracDenom.Majority


variable {B Ω : Type} [DecidableEq B] [DecidableEq Ω]
variable {M : Finset Ω} {U : Finset B} {V : Ω → Finset B} {n : ℕ} {a b : Ω}

theorem most (h : U ⊆ M.biUnion V) (hm : ∀ a ∈ M, (V a).card ≤ n)
    (ha : a ∈ M) (hs : M.card*n ≤ U.card+1) : n ≤ (V a).card + 1 := by
  have he : (∑ i ∈ M.erase a, (V i).card) ≤ (M.erase a).card * n := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum
      (s := M.erase a) (fun i hi => hm i (mem_erase.mp hi).2)
  have hk := (card_le_card h).trans card_biUnion_le
  rw [← sum_erase_add M _ ha] at hk
  rw [← card_erase_add_one ha,add_mul,one_mul] at hs
  omega

theorem small_meet (h : U ⊆ M.biUnion V) (hm : ∀ a ∈ M, (V a).card ≤ n)
    (ha : a ∈ M) (hb : b ∈ M) (hn : a ≠ b) (hs : M.card*n ≤ U.card+1) :
    (V a ∩ V b).card ≤ 1 := by
  have h' : U ⊆ (M.erase a).biUnion V ∪ V a := by
    rw [union_comm,← biUnion_insert,insert_erase ha]
    exact h
  have hc : V a ∩ V b ⊆ (M.erase a).biUnion V ∩ V a := by
    intro x hx
    obtain ⟨i,j⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨Ne.symm hn,hb⟩,j⟩,i⟩
  have h₁ := card_le_card h'
  have h₂ := card_le_card hc
  have h₃ := card_union_add_card_inter ((M.erase a).biUnion V) (V a)
  have h₄ := card_biUnion_le (s := M.erase a) (t := V)
  have h₅ : (∑ i ∈ M.erase a, (V i).card) ≤ (M.erase a).card * n := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum
      (s := M.erase a) (fun i hi => hm i (mem_erase.mp hi).2)
  have h₆ := hm a ha
  rw [← card_erase_add_one ha,add_mul,one_mul] at hs
  omega

end FracDenom.Majority
