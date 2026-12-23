/-
Nine points cannot have their pairs covered by six
intersecting families. No chromatic formula is required.
-/
import FracDenom.FivePairs

open SimpleGraph Finset
namespace FracDenom.Five

theorem count (r : ℕ) (hr : r ≤ 6) : (6-r)*3 < (9-r).choose 2 := by
  interval_cases r <;> decide

abbrev Point := Fin 9
abbrev Family := Finset (Finset Point)

theorem impossible (F : Fin 6 → Family) (h : ∀ i, ∀ A ∈ F i, A.card = 2)
    (hi : ∀ i, ∀ A ∈ F i, ∀ B ∈ F i, ¬ Disjoint A B)
    (hc : ∀ A, A.card = 2 → ∃ i, A ∈ F i) : False := by
  classical
  let S := univ.filter fun i => ∃ x, ∀ A ∈ F i, x ∈ A
  have hx (i) : ∃ x, i ∈ S → ∀ A ∈ F i, x ∈ A := by
    by_cases e : i ∈ S
    · obtain ⟨x,hx⟩ := (mem_filter.mp e).2
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun he => (e he).elim⟩
  choose x hx using hx
  let U := univ \ S.image x
  let R := univ \ S
  have he : U.powersetCard 2 ⊆ R.biUnion F := by
    intro A ha
    obtain ⟨hu,he⟩ := mem_powersetCard.mp ha
    obtain ⟨i,hi⟩ := hc A he
    refine mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun e => ?_⟩,hi⟩
    exact (mem_sdiff.mp (hu (hx i e A hi))).2 (mem_image_of_mem _ e)
  have hh (i) (hR : i ∈ R) : (F i).card ≤ 3 :=
    three _ (h i) (hi i) (fun e => (mem_sdiff.mp hR).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  have ha : 9-S.card ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left card_image_le _
  have hb : S.card ≤ 6 := by simpa using card_le_univ S
  apply (count S.card hb).not_ge
  calc
    _ ≤ U.card.choose 2 := Nat.choose_le_choose _ ha
    _ = (U.powersetCard 2).card := (card_powersetCard ..).symm
    _ ≤ (R.biUnion F).card := card_le_card he
    _ ≤ ∑ i ∈ R, (F i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ R, 3 := sum_le_sum hh
    _ = _ := by simp [R,card_sdiff_of_subset (subset_univ _)]

end FracDenom.Five
