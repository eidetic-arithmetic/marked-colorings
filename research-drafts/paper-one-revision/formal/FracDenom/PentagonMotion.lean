/-
All changes in a single time step occur at the same
position. The two exchanged letters are explicit.
-/
import FracDenom.PentagonLetters

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}

theorem current (h : (x-(z:Name a)).val = 0) :
    stage a z x = (-(2*(z:Site)),false) := by simp [stage,tile,h]

theorem previous (h : (x-(z:Name a)).val = 0) :
    stage a (z+1) x = (-(2*(z:Site))-1,true) := by
  have he : x = (z:Name a) := sub_eq_zero.mp (by
    rw [← ZMod.natCast_zmod_val (x-(z:Name a)),h,Nat.cast_zero])
  have hk : 1 < size a := by unfold size; omega
  have hc : (↑(size a) : Name a) = 0 := ZMod.natCast_self _
  have hu : x = ((z+1:ℕ):Name a) + ↑(size a-1) := by
    rw [he,Nat.cast_sub hk.le,hc,Nat.cast_succ,Nat.cast_one]; abel
  rw [hu,stage_at (by omega),tile,Nat.cast_sub hk.le,Nat.cast_succ,mod_five,Nat.cast_one]
  simp only [Prod.mk.injEq,decide_eq_true_eq]
  refine ⟨?_,by omega⟩
  rw [add_assoc,show (1:Site)+(3-1) = 3 by decide,mul_add,show (2:Site)*3 = 1 by decide]
  abel

theorem next_name (h : (x-(z:Name a)).val = 1) :
    stage a z x = (-(2*(z:Site))-2,true) ∧
    stage a (z+1) x = (-(2*(z:Site))-2,false) := by
  rw [stage_succ a z x (d := 0) h]
  rw [stage,tile,h]
  norm_num [mul_add]
  abel

theorem unchanged (h : 2 ≤ (x-(z:Name a)).val) : stage a (z+1) x = stage a z x := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have he : (x-(z:Name a)).val = (d+1)+1 := by omega
  rw [stage_succ a z x he]
  simp [stage,tile,he]

theorem changes (a z : ℕ) (x : Name a) {i : Site} (h : i ≠ -(2*(z:Site))-1) :
    sees (stage a z x) i ↔ sees (stage a (z+1) x) i := by
  have hv : ∀ b j : Site, j ≠ b-1 →
      (sees (b,false) j ↔ sees (b-1,true) j) ∧
      (sees (b-2,true) j ↔ sees (b-2,false) j) := by decide +kernel
  rcases lt_or_ge (x-(z:Name a)).val 2 with hu|hu
  · rcases (by omega : (x-(z:Name a)).val = 0 ∨ (x-(z:Name a)).val = 1) with e|e
    · rw [current e,previous e]; exact (hv _ _ h).1
    rw [(next_name e).1,(next_name e).2]; exact (hv _ _ h).2
  rw [unchanged hu]

end FracDenom.Pentagon
