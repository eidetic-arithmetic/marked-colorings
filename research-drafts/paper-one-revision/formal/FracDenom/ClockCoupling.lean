/-
The same relabeling identifies two consecutive lists with one step of the active circuit.
-/
import FracDenom.ClockSlots

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}

def small (h a z : ℕ) : Slot h a → Finset (Site h)
  | .inl c => tile (z:Site h) (2*c-(z:Color h)).val
  | .inr (i,_) => arc h i

theorem background (z : ℕ) (i : Site h) (j : ℕ) :
    point (z:Site h) (period (h-1)+period h*j+(offset z i).val) = i := by
  rw [point,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,add_zero,offset]
  linear_combination -i*twice h

theorem align (h a z : ℕ) (v : Slot h a) :
    stage z (place h a z v) = small h a z v := by
  rw [stage,residue]
  rcases v with c|⟨i,j⟩
  · rfl
  rw [index,tile,background,small,span,ite_eq_right (by unfold period; omega)]

theorem cast_residue {n p : ℕ} [NeZero n] [NeZero p] (he : n = p) (x : ZMod p) (z : ℕ) :
    (z:ZMod n)+(x-(z:ZMod p)).val = ↑x.val := by
  subst p
  simp

theorem base_alignment (h z : ℕ) : place h 0 z = place h 0 0 := by
  ext v
  rcases v with c|⟨_,j⟩
  · rw [place_def,index,place_def,index,cast_residue (show size h 0 = period (h-1) by simp [size])]
    simp
  exact Fin.elim0 j

theorem align_next (hp : 3 ≤ h) (a z : ℕ) (v : Slot h a) :
    stage (z+1) (place h a z v) = small h a (z+1) v := by
  have he := residue h a z v
  rcases v with c|⟨i,j⟩
  · change _ = small h 0 (z+1) (.inl c)
    rw [← align]
    rw [base_alignment h (z+1),← base_alignment h z]
    have hf := residue h 0 z (.inl c)
    rw [index] at he hf
    cases hd : (2*c-(z:Color h)).val with
    | zero => rw [previous hp (he.trans hd),previous hp (hf.trans hd)]
    | succ d => rw [stage_succ (he.trans hd),stage_succ (hf.trans hd)]
  rw [unchanged (by rw [he,index]; unfold period; omega),align]
  rfl

end FracDenom.OddPal
