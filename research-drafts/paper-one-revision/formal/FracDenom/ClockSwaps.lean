/-
At positive background size, every generating swap changes at most two positions. With no background it does so at a suitable time.
-/
import FracDenom.ClockExchange

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}

theorem tame (hp : 3 ≤ h) (ha : 0 < a) (x : Name h a) (z : ℕ) :
    Tame (stage z x) (stage z (x+(period h:Name h a))) := by
  have hn := large (h := h) ha
  have hx := ZMod.val_lt (x-(z:Name h a))
  rw [stage,stage,gap ha]
  generalize (x-(z:Name h a)).val = d at *
  by_cases hd : d+period h < size h a
  · have ht : point (z:Site h) (d+period h) = point (z:Site h) d := by
      rw [point,point,Nat.cast_add,ZMod.natCast_self,add_zero]
    rw [Nat.mod_eq_of_lt hd,tile,tile,ht,show span h (d+period h) = h by
      rw [span,ite_eq_right (by unfold period; omega)]]
    exact ⟨_,fun j hj _ => same_start (by omega) _ _ j hj⟩
  have ht : point (z:Site h) (d+period h-size h a) = point (z:Site h) d+1 := by
    rw [point,point,Nat.cast_sub (by omega),Nat.cast_add,
      ZMod.natCast_self,add_zero,mod_period (by omega)]
    linear_combination -twice h
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),tile,tile,ht,
    show span h d = h by rw [span,ite_eq_right (by omega)]]
  exact next_start (by omega) _ _

theorem tame_zero (hp : 3 ≤ h) (x : Name h 0) :
    ∃ z, Tame (stage z x) (stage z (x+(period h:Name h 0))) := by
  let z := (x-1).val
  have hh : 3 < size h 0 := by unfold size period; omega
  have hg : (period h:Name h 0) = 2 := by simpa using mod_letter (by omega : 0 < h) 0
  have hv : x = (z:Name h 0)+((1:ℕ):Name h 0) := by simp [z]
  have hu : x+(period h:Name h 0) = (z:Name h 0)+((3:ℕ):Name h 0) := by
    rw [hg,hv]; push_cast; ring
  have ht : point (z:Site h) 3 = point (z:Site h) 1+1 := by
    rw [point,point]; push_cast; linear_combination -twice h
  refine ⟨z,?_⟩
  rw [hu,hv,stage_at (by omega),stage_at hh,tile,tile,ht,
    show span h 1 = h by simp [span]]
  exact next_start (by omega) _ _

theorem tame_time (hp : 3 ≤ h) (x : Name h a) :
    ∃ z, Tame (stage z x) (stage z (x+(period h:Name h a))) := by
  cases a with
  | zero => exact tame_zero hp _
  | succ => exact ⟨0,tame hp (by omega) _ _⟩

end FracDenom.OddPal
