/-
Two changed positions suffice to compare walks. Near a full
trace the other trace also fits an interval.
-/
import FracDenom.ClockOverlap

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site h)}

def Close (A B : Finset (Site h)) :=
  ∃ S : Finset (Site h), S.card ≤ 2 ∧ ∀ i, i ∉ S → (i ∈ A ↔ i ∈ B)

theorem Close.count (v : Close A B) :
    A.card+B.card ≤ 2*(A ∩ B).card+2 := by
  obtain ⟨S,hs,hv⟩ := v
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

theorem Close.fits (v : Close A B) (hp : 0 < h) (hu : Rich A) (hv : Rich B)
    (he : A.card = h) : Fits B := by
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
  exact ha.rep.close hb.rep (n := 2) (by omega)

end FracDenom.OddPal
