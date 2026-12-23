/-
If too few names repeat, each further cell needs another name outside a fixed first cell.
-/
import FracDenom.BlocksTotals

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}

omit [Fintype I] [Fintype Ω] in
theorem repeated {J : Finset I} {r : ℕ} {A B : Finset Ω} {V : I → Finset Ω}
    (hk : A.card-r+2 ≤ J.card) (hc : ∀ i ∈ J, r ≤ (A ∩ V i).card)
    (hb : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a ∈ V i, a ∈ V j → a ∈ B) :
    r ≤ B.card := by
  by_contra! e
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < J.card)
  have hs (i : I) (hi : i ∈ J) : ∃ a, a ∈ A ∩ V i ∧ a ∉ B :=
    not_subset.mp fun h => e.not_ge ((hc i hi).trans (card_le_card h))
  have : Nonempty Ω := ⟨(hs x hx).choose⟩
  choose! f hf hg using hs
  have hn : Set.InjOn f ↑(J.erase x) := by
    intro i hi j hj he
    have hu := (mem_erase.mp hi).2
    have hv := (mem_erase.mp hj).2
    by_contra ha
    apply hg i hu
    apply hb i hu j hv ha (f i) (mem_inter.mp (hf i hu)).2
    rw [he]
    exact (mem_inter.mp (hf j hv)).2
  have ht : (J.erase x).image f ⊆ A \ (A ∩ V x) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne,hu⟩ := mem_erase.mp hi
    obtain ⟨hp,hq⟩ := mem_inter.mp (hf i hu)
    exact mem_sdiff.mpr ⟨hp,fun h => hg i hu (hb i hu x hx hne (f i) hq (mem_inter.mp h).2)⟩
  have h := card_le_card ht
  rw [card_image_of_injOn hn,card_erase_of_mem hx] at h
  have := card_sdiff_add_card_eq_card (inter_subset_left : A ∩ V x ⊆ A)
  have := hc x hx
  omega

omit [Fintype Ω] [DecidableEq Ω] in
theorem many_off {X J : Finset I} {u : ℕ} (hx : X.card + u ≤ Fintype.card I)
    (hj : J = univ \ X) : u ≤ J.card := by
  subst J
  have h := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at h
  omega

theorem Square.often (p : Square t d F) (x : I) (J : Finset I)
    (hj : J.card ≤ 1) (B : Finset Ω)
    (hb : ∀ i ∉ J, ∀ j ∉ J, i ≠ j → ∀ a ∈ F x i, a ∈ F x j → a ∈ B) :
    p.r ≤ B.card := by
  let K := univ \ (J ∪ bad p.C p.b)
  have hn : (bad p.C p.b).card + ((p.R x).card-p.r) ≤ d := p.turn.bad_left x
  have hl := card_union_le J (bad p.C p.b)
  have hw := p.room.wide
  apply repeated (A := p.R x) (V := F x) (J := K)
  · exact many_off (X := J ∪ bad p.C p.b) (by omega) rfl
  · intro i hi
    exact p.enough x (fun h => (mem_sdiff.mp hi).2 (mem_union_right _ h))
  · intro i hi j hj
    exact hb i (fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)) j
      (fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h))

end FracDenom.Blocks
