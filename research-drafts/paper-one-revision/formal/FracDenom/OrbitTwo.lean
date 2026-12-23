/-
Exchange at two positions p.h apart. The argument includes singleton traces at rank two.
-/
import FracDenom.OrbitOverlap

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

theorem Rep.start (v : Rep a A) (hp : 2 ≤ p.h) : anchor a ∈ A := by
  cases v with
  | large => exact self_mem (by omega) _
  | small => exact self_mem (by omega) _
  | inner _ _ _ hl _ => exact mem_erase.mpr ⟨Ne.symm hl,self_mem (by omega) _⟩

def Close (A B : Finset (Site p)) :=
  ∃ j : Site p, ∀ i : Site p, i ≠ j → i ≠ j+p.h → (i ∈ A ↔ i ∈ B)

theorem Close.symm (v : Close A B) : Close B A := by
  obtain ⟨j,hj⟩ := v
  exact ⟨j,fun i hi he => (hj i hi he).symm⟩

theorem Close.count (v : Close A B) :
    A.card+B.card ≤ 2*(A ∩ B).card+2 := by
  obtain ⟨j,hj⟩ := v
  let S : Finset (Site p) := {j,j+p.h}
  have hs : S.card ≤ 2 := card_le_two
  have hv (i : Site p) (hi : i ∉ S) : i ∈ A ↔ i ∈ B := by
    simp only [S,mem_insert,mem_singleton,not_or] at hi
    exact hj i hi.1 hi.2

  have hh : A ∪ B ⊆ (A ∩ B) ∪ S := by
    intro i hi
    by_cases he : i ∈ S
    · exact mem_union_right _ he
    rw [mem_union] at hi
    rw [mem_union,mem_inter,hv i he] at *
    tauto
  have hr := (card_le_card hh).trans (card_union_le ..)
  have hl := card_union_add_card_inter A B
  omega

theorem Close.fits (v : Close A B) (hp : 0 < p.h) (hu : Rich A) (hv : Rich B)
    (he : A.card = p.h) : Fits B := by
  rcases lt_or_eq_of_le (hv.clear.bound hp) with hl|hb
  · have hi := hv.many
    have := v.count
    have hs : B ⊆ A := by
      have hc : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hc ▸ inter_subset_left
    obtain ⟨j,hj⟩ := hu.clear.interval hp he
    have ht : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr
      (fun hv => hl.not_ge (he.ge.trans (card_le_card hv)))
    obtain ⟨i,hi⟩ := ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have hc : B = A.erase i :=
      eq_of_subset_of_card_le (fun _ h => mem_erase.mpr ⟨fun e => hb (e ▸ h),hs h⟩)
        (by rw [card_erase_of_mem ha]; omega)
    rw [hc,hj]
    exact fits_erase hp (hj ▸ ha)
  obtain ⟨i,hi⟩ := hv.clear.interval hp hb
  exact ⟨_,hi.symm ▸ Rep.large i⟩

theorem Close.bound (v : Close A B) (hu : Rich A) (hv : Rich B)
    (ha : Fits A) (hb : Fits B) :
    -2 ≤ jump (anchor (state A)) (anchor (state B)) ∧
    jump (anchor (state A)) (anchor (state B)) ≤ 2 := by
  have h₁ := hu.many
  have h₂ := hv.many
  have := v.count
  by_cases he : (A ∩ B).Nonempty
  · exact ha.rep.close hb.rep (n := 2) (by omega) he
  have hz : (A ∩ B).card = 0 := Nat.eq_zero_of_not_pos (mt card_pos.mp he)
  have hr := p.rank
  obtain ⟨j,hj⟩ := v
  let x := anchor (state A)
  let y := anchor (state B)
  have hx : x ∈ A := ha.rep.start hr
  have hy : y ∈ B := hb.rep.start hr
  have left : x = j ∨ x = j+p.h := by
    by_contra! ht
    exact he ⟨x,mem_inter.mpr ⟨hx,(hj x ht.1 ht.2).mp hx⟩⟩
  have right : y = j ∨ y = j+p.h := by
    by_contra! ht
    exact he ⟨y,mem_inter.mpr ⟨(hj y ht.1 ht.2).mpr hy,hy⟩⟩
  change -2 ≤ jump x y ∧ jump x y ≤ 2
  obtain ⟨h₃,h₄⟩ := forward (i := j) (le_refl p.h) rfl
  rcases left with hl|hl <;> rcases right with hu|hu <;>
    rw [hl,hu] <;> simp only [jump_stay,h₃,h₄] <;> omega

end FracDenom.Orbit
