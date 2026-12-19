/-
An exchange is an oriented move on a family of uniform sets. Both
directions change two specified memberships and nothing else.
-/
import FracDenom.DistantRates
import FracDenom.CircleTwins

open Finset SimpleGraph
namespace FracDenom.Palettes
variable {Ω : Type} [DecidableEq Ω] {x y z : Ω} {A B : Finset Ω} {s : ℕ}

structure Change (x y : Ω) (A B : Finset Ω) : Prop where
  old : x ∈ A
  fresh : y ∉ A
  used : y ∈ B
  lost : x ∉ B
  keep : ∀ z, z ≠ x → z ≠ y → (z ∈ A ↔ z ∈ B)

omit [DecidableEq Ω] in
lemma Change.ne (e : Change x y A B) : x ≠ y := by rintro rfl; exact e.fresh e.old

omit [DecidableEq Ω] in
lemma Change.flip (e : Change x y A B) : Change y x B A :=
  ⟨e.used,e.lost,e.old,e.fresh,fun _ h g => (e.keep _ g h).symm⟩

lemma Change.close (e : Change x y A B) : Switch.Close A B 1 := by
  apply le_trans _ (card_singleton x).le
  apply card_le_card
  intro z hz
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  apply mem_singleton.mpr
  exact by_contra fun he => h' ((e.keep z he (fun h₂ => e.fresh (h₂ ▸ h))).mp h)

omit [DecidableEq Ω] in
lemma Change.entry (e : Change x y A B) (z : Ω) :
    z ∈ B ↔ z = y ∨ z ≠ x ∧ z ∈ A := by
  by_cases h : z = y
  · simp [h,e.used]
  by_cases h' : z = x
  · simp [h',e.lost,e.ne]
  simp [h,h',e.keep z h' h]

omit [DecidableEq Ω] in
lemma Change.unique {C : Finset Ω} (e : Change x y A B) (d : Change x y A C) : B = C := by
  ext z; rw [e.entry,d.entry]

lemma change (h : x ∈ A) (e : y ∉ A) :
    ∃ B, Change x y A B ∧ B.card = A.card := by
  let B := insert y (A.erase x)
  have hn : x ≠ y := by rintro rfl; contradiction
  refine ⟨B,⟨h,e,mem_insert_self ..,by simp [B,hn],fun _ hi hj => by simp [B,hi,hj]⟩,?_⟩
  rw [show B = _ from rfl,card_insert_of_notMem (fun h => e (mem_of_mem_erase h)),
    card_erase_of_mem h]
  have := card_pos.mpr ⟨_,h⟩
  omega

theorem unchanged (h : x ∈ A ↔ y ∈ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (card_map ..).ge
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  change Equiv.swap x y w ∈ A
  by_cases hx : w = x
  · subst w; rw [Equiv.swap_apply_left]; exact h.mp hw
  by_cases hy : w = y
  · subst w; rw [Equiv.swap_apply_right]; exact h.mpr hw
  rwa [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem Change.map (e : Change x y A B) : A.map (Equiv.swap x y).toEmbedding = B := by
  have hm (z) : z ∈ A.map (Equiv.swap x y).toEmbedding ↔ Equiv.swap x y z ∈ A := by
    simp
  apply Change.unique _ e
  exact ⟨e.old,e.fresh,by rw [hm,Equiv.swap_apply_right]; exact e.old,
    by rw [hm,Equiv.swap_apply_left]; exact e.fresh,
    fun _ hx hy => by rw [hm,Equiv.swap_apply_of_ne_of_ne hx hy]⟩

end FracDenom.Palettes
