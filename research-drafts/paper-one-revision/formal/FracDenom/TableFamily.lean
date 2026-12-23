/-
Every independent family of at least star size is a star,
including the endpoint a = t.
-/
import FracDenom.TableStars

open Finset
namespace FracDenom.Interpolation
open Selection
variable {Ω : Type} [DecidableEq Ω] {U : Finset Ω} {A : Finset (Finset Ω)} {t a : ℕ}

theorem center (hn : t+2^t*t*t < U.card) (ha : a ≤ t)
    (hu : A ⊆ U.powersetCard t) (hi : ∀ X ∈ A, ∀ Y ∈ A, a ≤ (X ∩ Y).card)
    (hl : (U.card-a).choose (t-a) ≤ A.card) :
    ∃ T ∈ U.powersetCard a, A = column U t T := by
  have hp : 0 < (U.card-a).choose (t-a) := Nat.choose_pos (by omega)
  obtain ⟨B,hb⟩ := card_pos.mp (hp.trans_le hl)
  obtain ⟨hs,he⟩ := mem_powersetCard.mp (hu hb)
  suffices h : ∃ T ∈ U.powersetCard a, ∀ X ∈ A, T ⊆ X by
    obtain ⟨T,hT,hX⟩ := h
    exact ⟨T,hT,eq_of_subset_of_card_le (fun X hx =>
      mem_column.mpr ⟨hu hx,hX _ hx⟩) ((column_size hT ha).trans_le hl)⟩
  rcases ha.eq_or_lt with e|ha
  · subst a
    refine ⟨B,hu hb,fun X hx => ?_⟩
    exact (eq_of_subset_of_card_le inter_subset_left (he.trans_le (hi B hb X hx))).symm.subset.trans
      inter_subset_right
  by_contra! h
  let F := fun T => A.filter (T ⊆ ·)
  have hc : A ⊆ (B.powersetCard a).biUnion F := by
    intro X hx
    obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq (hi B hb X hx)
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht.trans inter_subset_left,ht'⟩,
      mem_filter.mpr ⟨hx,ht.trans inter_subset_right⟩⟩
  apply (rare ha hn).not_ge
  refine hl.trans ((card_le_card hc).trans (card_biUnion_le.trans (sum_cap _ ?_ ?_)))
  · rw [card_powersetCard,he]
    exact Nat.choose_le_two_pow ..
  intro T ht
  have hT := powersetCard_mono hs ht
  exact smaller_column hu hi hT ha (h _ hT)

theorem maximum_size (hn : t+2^t*t*t < U.card) (ha : a ≤ t)
    (hu : A ⊆ U.powersetCard t) (hi : ∀ X ∈ A, ∀ Y ∈ A, a ≤ (X ∩ Y).card) :
    A.card ≤ (U.card-a).choose (t-a) := by
  rcases le_total A.card ((U.card-a).choose (t-a)) with h|h
  · exact h
  obtain ⟨T,ht,rfl⟩ := center hn ha hu hi h
  exact (column_size ht ha).le

end FracDenom.Interpolation
