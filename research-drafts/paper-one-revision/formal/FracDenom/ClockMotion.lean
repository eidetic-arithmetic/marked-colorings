/-
One step interchanges the short letter and its successor in a single position. A complete sweep rotates the sites.
-/
import FracDenom.ClockLetters

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}

theorem point_shift (hp : 0 < h) (a : ℕ) (z : Site h) (d : ℕ) :
    point (z+(size h a:Site h)) d = point z d - 1 := by
  rw [point,point,mod_period hp]
  linear_combination twice h

theorem stage_shift (hp : 0 < h) (z : ℕ) (x : Name h a) (i : Site h) :
    i ∈ stage (z+size h a) x ↔ i+1 ∈ stage z x := by
  have he : (↑(size h a) : Name h a) = 0 := ZMod.natCast_self _
  rw [stage,stage,tile,tile,Nat.cast_add,Nat.cast_add,he,add_zero,point_shift hp,
    Rings.mem_val,Rings.mem_val,sub_sub_eq_add_sub]

theorem stage_full (z : ℕ) (x : Name h a) :
    stage (z+period h*size h a) x = stage z x := by
  simp [stage,Nat.cast_add,Nat.cast_mul]

theorem stage_at (hd : d < size h a) :
    stage z ((z:Name h a)+(d:Name h a)) = tile (z:Site h) d := by
  rw [stage,add_sub_cancel_left,ZMod.val_natCast_of_lt hd]

theorem previous (hp : 3 ≤ h) (he : (x-(z:Name h a)).val = 0) :
    stage (z+1) x = arc h (point (z:Site h) 0-1) := by
  have hv : x = (z:Name h a) := sub_eq_zero.mp (by
    rw [← ZMod.natCast_zmod_val (x-(z:Name h a)),he,Nat.cast_zero])
  have hk : 1 < size h a := by unfold size period; omega
  have hc : (↑(size h a) : Name h a) = 0 := ZMod.natCast_self _
  have hu : x = ((z+1:ℕ):Name h a) + ↑(size h a-1) := by
    rw [hv,Nat.cast_sub hk.le,hc,Nat.cast_succ,Nat.cast_one]; abel
  rw [hu,stage_at (by omega),tile,← point_shift (by omega) a,span,ite_eq_right (by omega)]
  congr 1
  unfold point
  rw [Nat.cast_sub hk.le,Nat.cast_succ,Nat.cast_zero,Nat.cast_one]
  ring

theorem stage_succ (he : (x-(z:Name h a)).val = d+1) :
    stage (z+1) x = arc (span h d) (point (z:Site h) (d+1)) := by
  have hh : x = ((z+1:ℕ):Name h a) + d := by
    have hv := ZMod.natCast_zmod_val (x-(z:Name h a))
    rw [he,Nat.cast_succ] at hv
    rw [Nat.cast_succ]
    linear_combination -hv
  have hv := ZMod.val_lt (x-(z:Name h a))
  rw [hh,stage_at (show d < size h a by omega),tile,point,point,Nat.cast_succ,Nat.cast_succ]
  congr 3
  ring

theorem unchanged (he : 2 ≤ (x-(z:Name h a)).val) : stage (z+1) x = stage z x := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le he
  have hv : (x-(z:Name h a)).val = (d+1)+1 := by omega
  rw [stage_succ hv]
  simp [stage,tile,hv,span]

theorem changes (hp : 3 ≤ h) (z : ℕ) (x : Name h a) :
    AtMost (point (z:Site h) 0-1) (stage z x) (stage (z+1) x) := by
  intro i hi
  rcases lt_or_ge (x-(z:Name h a)).val 2 with hu|hu
  · rcases (by omega : (x-(z:Name h a)).val = 0 ∨ (x-(z:Name h a)).val = 1) with he|he
    · rw [previous hp he,stage,he,tile,span,ite_eq_left rfl]
      have hv := erase_front (by omega) (point (z:Site h) 0 - 1)
      rw [sub_add_cancel] at hv
      rw [← hv,mem_erase,and_iff_right hi]
    have ht : last (point (z:Site h) 1) = point (z:Site h) 0-1 := by
      unfold last point
      push_cast
      ring
    rw [stage_succ (d := 0) he,stage,he,tile,span,span,ite_eq_left rfl,ite_eq_right one_ne_zero,
      ← erase_last (by omega),mem_erase,ht,and_iff_right hi]
  rw [unchanged hu]

end FracDenom.OddPal
