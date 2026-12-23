/-
An anchored trace is a full interval, its initial segment,
or an interval with an interior site missing.
-/
import FracDenom.ClockWait

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}

inductive Trace (h : ℕ)
  | full (j : Site h)
  | short (j : Site h)
  | dent (j i : Site h)

open Trace

def anchor : Trace h → Site h
  | full i | short i | dent i _ => i

def defect : Trace h → ℤ
  | full _ => 0
  | _ => 1

def C (d : ℕ) (c : Site h) (z : ℕ) : Trace h → ℤ
  | full i => wait d c z (last i) + d
  | short i => wait d c z (i-1)
  | dent _ j => wait d c z j + d

def D (d : ℕ) (c : Site h) (z : ℕ) : Trace h → ℤ
  | full i => wait d c z i
  | short i => wait d c z (last i) + 3*d
  | dent _ j => wait d c z j

def W (d : ℕ) (c : Site h) (z : ℕ) (a : Trace h) : ℤ :=
  defect a * (C d c z a + 1 - d)

inductive Change : Trace h → Trace h → Site h → Prop
  | stay (a : Trace h) (i : Site h) : Change a a i
  | end_out (j : Site h) : Change (full j) (short j) (last j)
  | front_in (j : Site h) : Change (short j) (full (j-1)) (j-1)
  | front_out (j : Site h) : Change (full (j-1)) (short j) (j-1)
  | end_in (j : Site h) : Change (short j) (full j) (last j)
  | remove (j i : Site h) : Change (full j) (dent j i) i
  | replace (j i : Site h) : Change (dent j i) (full j) i

theorem Change.reverse {a b : Trace h} (v : Change a b i) : Change b a i := by
  cases v <;> constructor

def jump (i j : Site h) : ℤ :=
  if (j-i).val ≤ h then (j-i).val else ((j-i).val:ℤ)-period h

theorem jump_stay (i : Site h) : jump i i = 0 := by simp [jump]

theorem jump_out (a : 0 < h) (i : Site h) : jump (i-1) i = 1 := by
  rw [jump,sub_sub_cancel,show (1:Site h).val = 1 from by
    simpa using ZMod.val_natCast_of_lt (n := period h) (a := 1) (by unfold period; omega)]
  simp [a.ne']

theorem jump_in (a : 0 < h) (i : Site h) : jump i (i-1) = -1 := by
  have hu : ((-1:Site h)).val = period h - 1 := by
    rw [show (-1:Site h) = ↑(period h-1) by
      rw [Nat.cast_sub (by unfold period; omega),ZMod.natCast_self,Nat.cast_one,zero_sub],
      ZMod.val_natCast_of_lt (by unfold period; omega)]
  rw [jump,sub_right_comm,sub_self,zero_sub,hu]
  unfold period
  split <;> omega

end FracDenom.OddPal
