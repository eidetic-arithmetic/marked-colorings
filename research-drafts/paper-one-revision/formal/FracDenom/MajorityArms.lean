/-
For a row and a column through one cell the two repetition counts sum to at least the fold.
-/
import FracDenom.MajorityRepeated

open Finset SimpleGraph
namespace FracDenom.Majority

open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U V : I → Finset Ω}
variable {i j : I} {t r b : ℕ} {a : Ω}

theorem arms (hs : 3 ≤ Fintype.card I)
    (hn : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I)
    (hu : ∀ x, (U x).card = t) (hv : ∀ x, (V x).card = t)
    (he : U i = V j)
    (ha : ∀ x y, x ≠ i → y ≠ j → Disjoint (U x) (V y)) :
    t ≤ (echoes U).card + (echoes V).card := by
  have hh : (univ.biUnion U) ∩ (univ.biUnion V) ⊆ U i := by
    intro a h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h₁
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp h₂
    by_cases h : x = i
    · exact h ▸ hx
    by_cases g : y = j
    · rw [he,← g]; exact hy
    exact (Finset.disjoint_left.mp (ha _ _ h g) hx hy).elim
  have hb := (card_le_card hh).trans_eq (hu i)
  have hc := card_union_add_card_inter (univ.biUnion U) (univ.biUnion V)
  have hd := card_le_univ ((univ.biUnion U) ∪ (univ.biUnion V))
  have h₁ := line_budget hu
  have h₂ := line_budget hv
  by_contra! h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk] at h₁ h₂ hn
  simp only [Nat.succ_eq_add_one,mul_add,mul_one] at h₁ h₂ hn
  have hg := Nat.mul_le_mul_right k hs
  omega

end FracDenom.Majority
