/-
An anchored trace is a full interval, its initial segment,
or an interval with an interior site missing.
-/
import FracDenom.OrbitWait

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}

inductive Trace (p : Band)
  | full (j : Site p)
  | short (j : Site p)
  | dent (j i : Site p)

open Trace

def anchor : Trace p → Site p
  | full i | short i | dent i _ => i

def defect : Trace p → ℤ
  | full _ => 0
  | _ => 1

def C (d : ℕ) (c : Site p) (z : ℕ) : Trace p → ℤ
  | full i => wait d c z (last i) + d
  | short i => wait d c z (i-1)
  | dent _ j => wait d c z j + d

def D (d : ℕ) (c : Site p) (z : ℕ) : Trace p → ℤ
  | full i => wait d c z i
  | short i => wait d c z (last i) + ↑(offset p d)
  | dent _ j => wait d c z j

def W (d : ℕ) (c : Site p) (z : ℕ) (a : Trace p) : ℤ :=
  defect a * (C d c z a + 1 - d)

inductive Change : Trace p → Trace p → Site p → Prop
  | stay (a : Trace p) (i : Site p) : Change a a i
  | end_out (j : Site p) : Change (full j) (short j) (last j)
  | front_in (j : Site p) : Change (short j) (full (j-1)) (j-1)
  | front_out (j : Site p) : Change (full (j-1)) (short j) (j-1)
  | end_in (j : Site p) : Change (short j) (full j) (last j)
  | remove (j i : Site p) : Change (full j) (dent j i) i
  | replace (j i : Site p) : Change (dent j i) (full j) i

theorem Change.reverse {a b : Trace p} (v : Change a b i) : Change b a i := by
  cases v <;> constructor

def jump (i j : Site p) : ℤ :=
  if (j-i).val ≤ p.h then (j-i).val else ((j-i).val:ℤ)-p.q

theorem jump_stay (i : Site p) : jump i i = 0 := by simp [jump]

theorem jump_out (a : 0 < p.h) (i : Site p) : jump (i-1) i = 1 := by
  rw [jump,sub_sub_cancel,show (1:Site p).val = 1 from by
    simpa using ZMod.val_natCast_of_lt (n := p.q) (a := 1) (by have := p.left.room; have := p.big; omega)]
  simp [a.ne']

theorem jump_in (a : 0 < p.h) (i : Site p) : jump i (i-1) = -1 := by
  have hu : ((-1:Site p)).val = p.q - 1 := by
    rw [show (-1:Site p) = ↑(p.q-1) by
      rw [Nat.cast_sub (by have := p.left.room; have := p.big; omega),ZMod.natCast_self,Nat.cast_one,zero_sub],
      ZMod.val_natCast_of_lt (by have := p.left.room; have := p.big; omega)]
  rw [jump,sub_right_comm,sub_self,zero_sub,hu]
  have := p.left.room
  split <;> omega

end FracDenom.Orbit
