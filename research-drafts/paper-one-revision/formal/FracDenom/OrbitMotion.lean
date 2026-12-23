/-
One step interchanges the short letter and its successor in a single position. A complete sweep rotates the sites.
-/
import FracDenom.OrbitLetters

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}

theorem point_shift (_hp : 0 < p.h) (a : ℕ) (z : Site p) (d : ℕ) :
    point (z+(size p a:Site p)) d = point z d - 1 := by
  rw [point,point]
  linear_combination -mod_period p a

theorem stage_shift (hp : 0 < p.h) (z : ℕ) (x : Name p a) (i : Site p) :
    i ∈ stage (z+size p a) x ↔ i+1 ∈ stage z x := by
  have he : (↑(size p a) : Name p a) = 0 := ZMod.natCast_self _
  rw [stage,stage,tile,tile,Nat.cast_add,Nat.cast_add,he,add_zero,point_shift hp,
    Rings.mem_val,Rings.mem_val,sub_sub_eq_add_sub]

theorem stage_full (z : ℕ) (x : Name p a) :
    stage (z+p.q*size p a) x = stage z x := by
  simp [stage,Nat.cast_add,Nat.cast_mul]

theorem stage_at (hd : d < size p a) :
    stage z ((z:Name p a)+(d:Name p a)) = tile (z:Site p) d := by
  rw [stage,add_sub_cancel_left,ZMod.val_natCast_of_lt hd]

theorem previous (_hp : 2 ≤ p.h) (he : (x-(z:Name p a)).val = 0) :
    stage (z+1) x = arc p.h (point (z:Site p) 0-1) := by
  have hv : x = (z:Name p a) := sub_eq_zero.mp (by
    rw [← ZMod.natCast_zmod_val (x-(z:Name p a)),he,Nat.cast_zero])
  have hk : 1 < size p a := by unfold size; have := p.right.three; omega
  have hc : (↑(size p a) : Name p a) = 0 := ZMod.natCast_self _
  have hu : x = ((z+1:ℕ):Name p a) + ↑(size p a-1) := by
    rw [hv,Nat.cast_sub hk.le,hc,Nat.cast_succ,Nat.cast_one]; abel
  rw [hu,stage_at (by omega),tile,← point_shift (by omega) a,span,ite_eq_right (by omega)]
  congr 1
  unfold point
  rw [Nat.cast_sub hk.le,Nat.cast_succ,Nat.cast_zero,Nat.cast_one]
  ring

theorem stage_succ (he : (x-(z:Name p a)).val = d+1) :
    stage (z+1) x = arc (span p d) (point (z:Site p) (d+1)) := by
  have hh : x = ((z+1:ℕ):Name p a) + d := by
    have hv := ZMod.natCast_zmod_val (x-(z:Name p a))
    rw [he,Nat.cast_succ] at hv
    rw [Nat.cast_succ]
    linear_combination -hv
  have hv := ZMod.val_lt (x-(z:Name p a))
  rw [hh,stage_at (show d < size p a by omega),tile,point,point,Nat.cast_succ,Nat.cast_succ]
  congr 3
  ring

theorem unchanged (he : 2 ≤ (x-(z:Name p a)).val) : stage (z+1) x = stage z x := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le he
  have hv : (x-(z:Name p a)).val = (d+1)+1 := by omega
  rw [stage_succ hv]
  simp [stage,tile,hv,span]

theorem changes (hp : 2 ≤ p.h) (z : ℕ) (x : Name p a) :
    AtMost (point (z:Site p) 0-1) (stage z x) (stage (z+1) x) := by
  intro i hi
  rcases lt_or_ge (x-(z:Name p a)).val 2 with hu|hu
  · rcases (by omega : (x-(z:Name p a)).val = 0 ∨ (x-(z:Name p a)).val = 1) with he|he
    · rw [previous hp he,stage,he,tile,span,ite_eq_left rfl]
      have hv := erase_front (by omega) (point (z:Site p) 0 - 1)
      rw [sub_add_cancel] at hv
      rw [← hv,mem_erase,and_iff_right hi]
    have ht : last (point (z:Site p) 1) = point (z:Site p) 0-1 := by
      unfold last point
      push_cast
      ring
    rw [stage_succ (d := 0) he,stage,he,tile,span,span,ite_eq_left rfl,ite_eq_right one_ne_zero,
      ← erase_last (by omega),mem_erase,ht,and_iff_right hi]
  rw [unchanged hu]

end FracDenom.Orbit
