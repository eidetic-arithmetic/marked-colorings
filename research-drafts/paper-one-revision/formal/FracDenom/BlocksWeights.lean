/-
Disjoint shifted diagonals force more missing names than the number of spares.
-/
import FracDenom.BlocksOmission

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

omit [DecidableEq I] in
theorem unused (w : Room I Ω t d) {Z : I → Finset Ω} (hs : ∀ i, (Z i).card = t)
    (ha : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) :
    ((univ.biUnion Z)ᶜ).card = d := by
  rw [card_compl,w.size,card_biUnion (fun i _ j _ h => ha i j h),
    sum_const_nat (fun i _ => hs i), card_univ]
  omega

theorem Cube.weights [AddGroup I] (p : Cube t d W) (high : 3*d < Fintype.card I) :
    p.face.b + p.rot.face.b + p.rot.rot.face.b = t := by
  by_contra he
  have hw := p.room.wide
  obtain ⟨r,hr⟩ := card_pos.mp (many_off (X := ({0} : Finset I)) (u := 1)
    (by rw [card_singleton]; omega) rfl)
  have hr0 : r ≠ 0 := fun h => (mem_sdiff.mp hr).2 (mem_singleton.mpr h)
  let S : Finset I := {r,0}ᶜ
  have hs : S.card = Fintype.card I-2 := by simp only [S,card_compl,card_pair hr0]
  have ht (k : I) : ∃ i a, Lines W a i (i+r) (i+k) :=
    p.changed high he (Equiv.addRight r) (Equiv.addRight k)
  choose x f hf using ht
  have hi : Function.Injective f := by
    intro a b e
    have hl := hf a
    rw [e] at hl
    obtain ⟨hx,-,hz⟩ := p.unique hl (hf b)
    rw [hx] at hz
    exact add_left_cancel hz
  let Z i := W i i i
  have hu := unused p.room (Z := Z) (fun i => p.size i i i)
    (fun _ _ h => p.apart h h h)
  have hl : S.image f ⊆ (univ.biUnion Z)ᶜ := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    simp only [S,mem_compl,mem_insert,mem_singleton,not_or] at hk
    apply mem_compl.mpr
    intro e
    obtain ⟨i,_,he⟩ := mem_biUnion.mp e
    apply p.missing (hf k) _ _ _ i he
    · simpa using hr0
    · exact fun h => hk.1 (add_left_cancel h.symm)
    · simpa using hk.2
  have h := card_le_card hl
  rw [card_image_of_injective S hi,hu,hs] at h
  omega

end FracDenom.Blocks
