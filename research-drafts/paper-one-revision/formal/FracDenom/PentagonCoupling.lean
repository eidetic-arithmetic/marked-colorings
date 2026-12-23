/-
A single change of coordinates identifies two successive frames
with a step on the three active letters.
-/
import FracDenom.PentagonMotion
import FracDenom.PentagonSlots

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}

def small (a z : ℕ) : Slot a → State
  | .inl c => stage 0 z c
  | .inr (i,_) => (i,true)

theorem residue (a z : ℕ) (u : Slot a) :
    (place a z u-(z:Name a)).val = index a z u := by
  rw [place_def,add_sub_cancel_left,ZMod.val_natCast_of_lt (bound a z u)]

theorem background (z : ℕ) (i : Site) (j : ℕ) :
    -(2*((z:Site)+ ↑(3+5*j+(offset z i).val))) = i := by
  rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,
    show ((5:ℕ):Site) = 0 by decide,zero_mul,add_zero]
  change -(2*((z:Site)+ (3+offset z i))) = i
  exact (show ∀ x y : Site, -(2*(x+(3+(2*y-3-x)))) = y by decide +kernel) z i

theorem align (a z : ℕ) (u : Slot a) :
    stage a z (place a z u) = small a z u := by
  rw [stage,residue]
  rcases u with c|⟨i,j⟩
  · rfl
  rw [index,tile,background,small,decide_eq_true (by omega)]

theorem align_next (a z : ℕ) (u : Slot a) :
    stage a (z+1) (place a z u) = small a (z+1) u := by
  have he := residue a z u
  rcases u with c|⟨i,j⟩
  · rw [small]
    rw [index] at he
    cases hd : (c-(z:Color)).val with
    | zero => rw [previous (he.trans hd),previous hd]
    | succ d => rw [stage_succ a z _ (he.trans hd),stage_succ 0 z c hd]
  rw [unchanged (by rw [he,index]; omega),align]
  rfl

end FracDenom.Pentagon
