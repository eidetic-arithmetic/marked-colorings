/-
An interval containing both extreme points is determined.
An initial segment can be completed at either end.
-/
import FracDenom.ClockIntervals

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site h)}

theorem left_of_gap (hu : n < h) (hi : i ∈ arc h j) (hk : i+n ∈ arc h j) :
    ∃ t : ℕ, t+n < h ∧ j+t = i := by
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hi
  obtain ⟨u,hv,he⟩ := mem_arc.mp hk
  rw [add_assoc,← Nat.cast_add] at he
  have he' := Rings.cast_eq (by unfold period; omega : u < period h)
    (by unfold period; omega : t+n < period h) (add_left_cancel he)
  exact ⟨t,by omega,rfl⟩

theorem end_mem (hp : 0 < h) (i : Site h) : last i ∈ arc h i :=
  mem_arc.mpr ⟨h-1,by omega,by rw [Nat.cast_sub hp,Nat.cast_one,last,add_sub_assoc]⟩

theorem full_host (hp : 0 < h) (hi : i ∈ arc h j) (hk : last i ∈ arc h j) : j = i := by
  obtain ⟨t,ht,he⟩ := left_of_gap (n := h-1) (by omega) hi (by
    rw [Nat.cast_sub hp,Nat.cast_one,← add_sub_assoc]; exact hk)
  simpa only [show t = 0 by omega,Nat.cast_zero,add_zero] using he

theorem short_host (hp : 2 ≤ h) (he : arc (h-1) i ⊆ arc h j) : j = i ∨ j = i-1 := by
  have hi := he (self_mem (by omega) i)
  have hk := he (mem_arc.mpr ⟨h-2,by omega,rfl⟩)
  obtain ⟨t,ht,hu⟩ := left_of_gap (n := h-2) (by omega) hi hk
  rcases (by omega : t = 0 ∨ t = 1) with hv|hv
  · left; simpa [hv] using hu
  right; rw [eq_sub_iff_add_eq]; simpa [hv] using hu

theorem shorter (i : Site h) : arc (h-1) i ⊆ arc h i := by
  intro j hj
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hj
  exact mem_arc.mpr ⟨t,by omega,rfl⟩

theorem trimmed (hp : 0 < h) (i : Site h) : last i ∉ arc (h-1) i := by
  rw [Rings.mem_val,last,show i+h-1-i=(h:Site h)-1 by abel,
    ← Nat.cast_one (R := Site h),← Nat.cast_sub hp,
    ZMod.val_natCast_of_lt (by unfold period; omega)]
  exact lt_irrefl _

theorem front (i : Site h) : i-1 ∉ arc (h-1) i := by
  rw [Rings.mem_val,show i-1-i= -(1:Site h) by abel,
    show -(1:Site h) = ↑(period h-1) by
      rw [Nat.cast_sub (by unfold period; omega),ZMod.natCast_self,Nat.cast_one,zero_sub],
    ZMod.val_natCast_of_lt (by unfold period; omega)]
  unfold period; omega

end FracDenom.OddPal
