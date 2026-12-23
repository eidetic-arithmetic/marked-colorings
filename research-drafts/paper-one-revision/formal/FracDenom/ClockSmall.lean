/-
Roles of the two shorter odd cycles. Only the first can wind.
-/
import FracDenom.ClockForce
import FracDenom.ClockDetect

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}
variable {R : Site h → Finset (Site m)} {r : ℕ}
open Rings (arc mem_arc arc_card self_mem)
variable {x y : Site m}

theorem single_step (hp : 3 ≤ h) : Speed h (h-1) 1 (-(h-1:ℕ):Site (h-1)) := by
  refine ⟨⟨hp,by decide,by unfold period; omega⟩,by omega,?_⟩
  rw [show period h = period (h-1)+2 by unfold period; omega,Nat.cast_add,
    ZMod.natCast_self,zero_add,Nat.cast_two]
  linear_combination -twice (h-1)

theorem double_step (hp : 3 ≤ h) : Speed h (h-2) 2 (((h-2:ℕ):Site (h-2))^2) := by
  refine ⟨⟨hp,by decide,by unfold period; omega⟩,by omega,?_⟩
  rw [show period h = period (h-2)+4 by unfold period; omega,Nat.cast_add,
    ZMod.natCast_self,zero_add,Nat.cast_ofNat]
  linear_combination (2*((h-2:ℕ):Site (h-2))-1) * twice (h-2)

def smaller (h z : ℕ) : Site h → Site (h-2) :=
  roll (((h-2:ℕ):Site (h-2))^2) 0 2 (-1) z

theorem smaller_maps (hp : 3 ≤ h) (z : ℕ) : Maps (smaller h z) :=
  (double_step hp).maps _ _ _

theorem smaller_step (h z : ℕ) :
    ∃ i, ∀ j, j ≠ i → smaller h z j = smaller h (z+1) j := by
  obtain ⟨i,_,hi⟩ := (two_solo h).move (-1) z (((h-2:ℕ):Site (h-2))^2) 0
  exact ⟨_,hi⟩

theorem smaller_shift (hp : 3 ≤ h) (z : ℕ) (i : Site h) :
    smaller h (z+period (h-2)) i = smaller h z (i+1) :=
  (double_step hp).rotation ..

theorem smaller_onto (hp : 3 ≤ h) (i : Site h) (x : Site (h-2)) :
    ∃ z, smaller h z i = x := by
  refine ⟨0+(x-smaller h 0 i).val*period h,?_⟩
  unfold smaller
  rw [(double_step hp).laps,ZMod.natCast_zmod_val,add_sub_cancel]

theorem no_small_turn {R : Site h → Finset (Site (h-2))}
    (hp : 3 ≤ h) (a : Rows R) (r : ℕ) :
    wind (fun z => read (hits R (smaller h (r+z)))) (period h*period (h-2)) = 0 := by
  by_contra hw
  obtain ⟨x,hx⟩ := a.common (double_step hp) (two_solo h) (b := 0) (c := -1) (r := r) hw
  exact a.exclude (by omega) (by omega) (x := x) (fun i y => (hx i y).mp)

end FracDenom.OddPal
