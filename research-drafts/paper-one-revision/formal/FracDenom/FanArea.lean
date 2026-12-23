/-
Count the possible nodes of the subtraction tree inside two
rectangles. Group additional digits by the sum of the weights.
-/
import FracDenom.FanDigits

open Finset
namespace FracDenom.Fan

abbrev Pair := ℕ × ℕ

def square (N : ℕ) := Icc 1 N ×ˢ Icc 1 N
def total (p : Pair) := p.1+p.2
def active (N d : ℕ) :=
  (square N).filter fun p => total p ≤ N ∧ (p.1 ≤ N/2^d ∨ p.2 ≤ N/2^d)

variable {N d s : ℕ} {p : Pair}

theorem active_iff : p ∈ active N d ↔
    0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 ≤ N ∧ (p.1 ≤ N/2^d ∨ p.2 ≤ N/2^d) := by
  unfold active square
  rw [mem_filter,mem_product,mem_Icc,mem_Icc]
  unfold total
  omega

theorem area (N d : ℕ) : #(active N d) ≤ 2*(N*(N/2^d)) := by
  let L := Icc 1 (N/2^d) ×ˢ Icc 1 N
  let R := Icc 1 N ×ˢ Icc 1 (N/2^d)
  have f : active N d ⊆ L ∪ R := by
    intro p g
    obtain ⟨a,b,c,e⟩ := active_iff.mp g
    rcases e with h|h
    · exact mem_union_left _ (mem_product.mpr
        ⟨mem_Icc.mpr ⟨a,h⟩,mem_Icc.mpr ⟨b,by omega⟩⟩)
    exact mem_union_right _ (mem_product.mpr
      ⟨mem_Icc.mpr ⟨a,by omega⟩,mem_Icc.mpr ⟨b,h⟩⟩)
  apply ((card_le_card f).trans (card_union_le L R)).trans
  simp [L,R,Nat.card_Icc]
  exact le_of_eq (by ring)

theorem row (N d s : ℕ) : #((active N d).filter (fun p => total p = s)) ≤ s := by
  let Q := (active N d).filter (fun p => total p = s)
  have f : Q.image Prod.fst ⊆ Icc 1 s := by
    intro u g
    obtain ⟨p,e,rfl⟩ := mem_image.mp g
    obtain ⟨h,rfl⟩ := mem_filter.mp e
    exact mem_Icc.mpr ⟨(active_iff.mp h).1,Nat.le_add_right _ _⟩
  have i : Set.InjOn Prod.fst (Q : Set Pair) := by
    intro p g q h e
    have u : p.1+p.2 = s := (mem_filter.mp g).2
    have v : q.1+q.2 = s := (mem_filter.mp h).2
    exact Prod.ext e (by omega)
  have h := card_le_card f
  rw [card_image_of_injOn i,Nat.card_Icc] at h
  exact h.trans (by omega)

theorem fees (N d : ℕ) :
    ∑ p ∈ active N d, fee N d (total p) ≤ 2*(N*(N/2^d)) := by
  have f (p) (g : p ∈ active N d) : total p ∈ Icc 1 N := by
    obtain ⟨a,b,c,_⟩ := active_iff.mp g
    exact mem_Icc.mpr ⟨by unfold total; omega,c⟩
  rw [← sum_fiberwise_of_maps_to f]
  have step (s : ℕ) (_ : s ∈ Icc 1 N) :
      ∑ p ∈ (active N d).filter (fun p => total p = s), fee N d (total p) ≤
        N * tail N d s := by
    calc
      _ = #((active N d).filter (fun p => total p = s)) * fee N d s := by
        rw [← smul_eq_mul,← sum_const]
        exact sum_congr rfl fun _ h => congrArg _ (mem_filter.mp h).2
      _ ≤ s * fee N d s := Nat.mul_le_mul_right _ (row N d s)
      _ ≤ _ := by
        rw [fee,← mul_assoc,mul_comm s (N/s)]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  apply (sum_le_sum step).trans
  rw [← mul_sum,mul_left_comm 2 N]
  exact Nat.mul_le_mul_left _ (tails ..)

end FracDenom.Fan
