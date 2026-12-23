/-
Count incidences on normal rows. Outside the distinguished set a name occurs at most twice.
-/
import FracDenom.BlocksMarking

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

omit [Fintype I] [Fintype Ω] [DecidableEq I] in
theorem occurrences {A P : Finset Ω} {J : Finset I} {V : I → Finset Ω} {b : ℕ}
    (h : ∀ i ∈ J, b ≤ (A ∩ V i).card) (he : ∀ a ∉ P, (J.filter fun i => a ∈ V i).card ≤ 2) :
    J.card * b ≤ 2*A.card + (J.card-2)*P.card := by
  have hs : J.card * b ≤ ∑ i ∈ J, (A ∩ V i).card := by
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum h)
  have hh (i : I) : (A ∩ V i).card = ∑ a ∈ A, if a ∈ V i then 1 else 0 := by
    rw [← card_filter]
    congr 1
  simp_rw [hh] at hs
  rw [sum_comm] at hs
  have h₁ (a : Ω) : (∑ i ∈ J, if a ∈ V i then 1 else 0) ≤
      2 + (if a ∈ P then J.card-2 else 0) := by
    rw [← card_filter]
    split
    · have := card_filter_le J (fun i => a ∈ V i)
      omega
    next hax => exact he a hax
  have h₂ := hs.trans (sum_le_sum (fun a _ => h₁ a))
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h₂
  rw [mul_comm 2,mul_comm _ P.card]
  have hk : (A.filter (· ∈ P)).card ≤ P.card :=
    card_le_card fun _ ha => (mem_filter.mp ha).2
  exact h₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

theorem Cube.twice (p : Cube t d W) (m : Marking W) (x : I) (a : Ω) (ha : a ∉ m.P x)
    (J : Finset I) : (J.filter fun i => a ∈ W x i i).card ≤ 2 := by
  by_cases h : a ∈ m.M
  · obtain ⟨u,v,w,he,hx⟩ := m.first.2 a h x
    have hs : (J.filter fun i => a ∈ W x i i) ⊆ insert v {w} := by
      intro i hi
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact Finset.disjoint_left.mp (p.apart hx hn.1 hn.2) (mem_filter.mp hi).2 he
    exact (card_le_card hs).trans ((card_insert_le v {w}).trans (by simp))
  have hh : (J.filter fun i => a ∈ W x i i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have he := (mem_filter.mp hj).2
    rcases m.seen x i i a (mem_filter.mp hi).2 with h₀ | h₁ | h₂ | h₃
    · contradiction
    · exact m.second.1 i a h₁ j j x he
    · exact m.third.1 i a h₂ j x j he
    contradiction
  omega

end FracDenom.Blocks
