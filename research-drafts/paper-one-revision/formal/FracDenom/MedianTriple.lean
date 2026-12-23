/-
It suffices to compare three extensions of a background at a time.
-/
import FracDenom.MedianChoices

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω : Type} [DecidableEq α] [DecidableEq Ω] {t c : ℕ}
    {U V : α → Finset Ω} {E A B : Finset α} {x y z : α} {a b : Ω}

theorem Tests.three (h : Tests c t U E) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) :
    ∃ A ⊆ E, A.card = c+1 ∧ x ∈ A ∧ y ∈ A ∧ z ∈ A := by
  have ht : ({x,y,z} : Finset α).card ≤ c+1 := by
    have := h.enough
    have := card_insert_le x ({y,z} : Finset α)
    have := card_insert_le y ({z} : Finset α)
    rw [card_singleton] at this
    omega
  obtain ⟨A,ha,hb,he⟩ := exists_subsuperset_card_eq (show ({x,y,z} : Finset α) ⊆ E by
    exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) ht h.room
  exact ⟨A,hb,he,ha (by simp),ha (by simp),ha (by simp)⟩

theorem Tests.quiet (h : Tests c t U E) (u : ¬ Active c t U E) :
    ∃ T, T.card ≤ t+1 ∧ ∀ x ∈ E, U x ⊆ T := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by have := h.room; omega)
  by_cases hu : ∀ y ∈ E, U y = U x
  · exact ⟨U x,by rw [h.size x hx]; omega,fun y hy => (hu y hy).subset⟩
  push Not at hu
  obtain ⟨y,hy,he⟩ := hu
  have hh : t+1 ≤ (U x ∪ U y).card := by
    have hv : ¬ U y ⊆ U x := fun e => he (eq_of_subset_of_card_le e (by rw [h.size x hx,h.size y hy]))
    have hl : U x ⊂ U x ∪ U y := ⟨subset_union_left,fun e => hv (subset_union_right.trans e)⟩
    simpa [h.size x hx] using card_lt_card hl
  have claim (z) (hz : z ∈ E) : (U x ∪ U y).card ≤ t+1 ∧ U z ⊆ U x ∪ U y := by
    obtain ⟨A,ha,hb,h1,h2,h3⟩ := h.three hx hy hz
    have hn : Narrow t (fun i : A => U i.val) :=
      by_contra fun hw => u ⟨A,ha,hb,hw⟩
    obtain ⟨T,ht,ht'⟩ := hn
    have hl : U x ∪ U y = T :=
      eq_of_subset_of_card_le (union_subset (ht' ⟨_,h1⟩) (ht' ⟨_,h2⟩)) (ht.trans hh)
    rw [hl]
    exact ⟨ht,ht' ⟨_,h3⟩⟩
  exact ⟨_,(claim x hx).1,fun z hz => (claim z hz).2⟩

end FracDenom.Median
