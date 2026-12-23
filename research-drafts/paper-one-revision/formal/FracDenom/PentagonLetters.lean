/-
Number the letters in order of becoming singletons. At each
time the next two letters make the only change.
-/
import FracDenom.PentagonCircuit

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}

def size (a : ℕ) := 5*a+3
def fold (a : ℕ) := 2*a+1
instance (a : ℕ) : NeZero (size a) := ⟨by unfold size; omega⟩
abbrev Name (a : ℕ) := ZMod (size a)
abbrev ListAt (a : ℕ) := {X : Finset (Name a) // X.card = fold a}

theorem width (a : ℕ) : 2*fold a < size a := by unfold fold size; omega

theorem mod_five (a : ℕ) : (size a : Site) = 3 := by
  unfold size
  push_cast
  rw [show (5 : Site) = 0 by decide]
  simp

def tile (z : Site) (d : ℕ) : State :=
  (-(2*(z+d)),decide (0 < d))

def stage (a z : ℕ) (x : Name a) : State := tile z (x-(z:Name a)).val

theorem stage_shift (a z : ℕ) (x : Name a) :
    stage a (z+size a) x = turn (stage a z x) := by
  have he : (↑(size a) : Name a) = 0 := ZMod.natCast_self _
  have hf : (2:Site)*3 = 1 := by decide
  unfold stage tile turn
  simp only [Nat.cast_add,mod_five,he,add_zero]
  simp only [Prod.mk.injEq,and_true]
  rw [mul_add,mul_add,mul_add,hf]
  abel

theorem stage_full (a z : ℕ) (x : Name a) :
    stage a (z+5*size a) x = stage a z x := by
  simp [stage,Nat.cast_add,Nat.cast_mul,show (5:Site) = 0 by decide]

theorem stage_at {d : ℕ} (hd : d < size a) :
    stage a z ((z:Name a)+d) = tile z d := by
  rw [stage,add_sub_cancel_left,ZMod.val_natCast_of_lt hd]

theorem stage_succ (a z : ℕ) (x : Name a) {d : ℕ} (e : (x-(z:Name a)).val = d+1) :
    stage a (z+1) x = (-(2*((z:Site)+(d+1:ℕ))),decide (0 < d)) := by
  have hh : x = ((z+1:ℕ):Name a) + d := by
    have he := ZMod.natCast_zmod_val (x-(z:Name a))
    rw [e,Nat.cast_succ] at he
    rw [Nat.cast_succ]
    linear_combination -he
  have he := ZMod.val_lt (x-(z:Name a))
  rw [hh,stage_at (show d < size a by omega),tile,Nat.cast_succ,Nat.cast_succ]
  congr 2
  ring

end FracDenom.Pentagon
