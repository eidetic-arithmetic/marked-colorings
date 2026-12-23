/-
The pairs used to bound an independent class on a circle.
A class of size at least k-1 leaves at most one pair empty.
-/
import FracDenom.CircleSet

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings

variable {p k i j : ℕ} [NeZero p] {A : Finset (ZMod p)} {a b : ZMod p}
    (h : Ratio p k) (hi : (circle p k).IsIndepSet (A : Set (ZMod p)))

include h hi

theorem locate (ha : a ∈ A) (hb : b ∈ A) :
    ∃ i : ℕ, i < k ∧ (b = a-i ∨ b = a-i+k) := by
  have hd : ¬ Disjoint (arc k a) (arc k b) := fun he =>
    let e := adj_of_disjoint h.den he
    hi ha hb e.ne e
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨u,hu,rfl⟩ := mem_arc.mp hz
  obtain ⟨v,hv,he⟩ := mem_arc.mp hz'
  rcases le_or_gt u v with hw|hw
  · exact ⟨v-u,by omega,Or.inl (by rw [Nat.cast_sub hw]; linear_combination he)⟩
  refine ⟨k-(u-v),by omega,Or.inr ?_⟩
  rw [Nat.cast_sub (by omega : u-v ≤ k),Nat.cast_sub hw.le]
  linear_combination he

theorem exclude (hl : a-j ∈ A) (hr : a-i+k ∈ A) (he : i ≤ j)
    (hb : k+(j-i)+k ≤ p) : False := by
  have hh := jump h (a-j) (n := k+(j-i)) (by omega) hb
  rw [Nat.cast_add,Nat.cast_sub he,show a-j+(k+((j:ZMod p)-i)) = a-i+k by abel] at hh
  exact hi hl hr hh.ne hh

def Active (A : Finset (ZMod p)) (k : ℕ) (a : ZMod p) (i : ℕ) :=
  a-i ∈ A ∨ a-i+k ∈ A

theorem near (ha : a ∈ A) (hc : k ≤ A.card+1) (hi' : i < k) (hj : j < k) (he : i ≠ j) :
    Active A k a i ∨ Active A k a j := by
  classical
  by_contra! hu
  let S := ((range k).erase i).erase j
  let f (u : ℕ) := if a-u ∈ A then a-u else a-u+k
  have hs : S.card = k-1-1 := by
    rw [show S = _ from rfl,card_erase_of_mem (mem_erase.mpr ⟨he.symm,mem_range.mpr hj⟩),
      card_erase_of_mem (mem_range.mpr hi'),card_range]
  have hx : A ⊆ S.image f := by
    intro b hb
    obtain ⟨u,hl,hh⟩ := locate h hi ha hb
    have hw : Active A k a u := hh.elim (fun e => Or.inl (e ▸ hb)) (fun e => Or.inr (e ▸ hb))
    refine mem_image.mpr ⟨u,mem_erase.mpr ⟨fun e => hu.2 (e ▸ hw),
      mem_erase.mpr ⟨fun e => hu.1 (e ▸ hw),mem_range.mpr hl⟩⟩,?_⟩
    rcases hh with rfl|rfl
    · simp [f,hb]
    have hn : a-u ∉ A := fun e => exclude h hi e hb le_rfl (by have := h.room; omega)
    simp [f,hn]
  have := (card_le_card hx).trans card_image_le
  omega

end FracDenom.Farey
