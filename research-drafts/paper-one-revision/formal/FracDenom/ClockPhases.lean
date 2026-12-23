/-
Positions modulo 2h+1. During the small circuit only one
position is eligible to change at a given time.
-/
import FracDenom.PentagonConverse

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}

def period (h : ℕ) := 2*h+1
instance (h : ℕ) : NeZero (period h) := ⟨by unfold period; omega⟩
abbrev Site (h : ℕ) := ZMod (period h)

structure Pace (h d : ℕ) : Prop where
  wide : 3 ≤ h
  pos : 0 < d
  room : 3*d < period h

variable {i j k c : Site h}

theorem twice (h : ℕ) : 2*(h:Site h) = -1 := by
  have hu := ZMod.natCast_self (period h)
  change (((2*h+1 : ℕ):Site h)) = 0 at hu
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one] at hu
  exact eq_neg_of_add_eq_zero_left hu

def last (i : Site h) := i+h-1
def phase (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) := 2*d*i+c-z
def wait (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) : ℤ := (phase d c z i).val

theorem phase_last (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    phase d c z (last i) = phase d c z i - ↑(3*d:ℕ) := by
  rw [last,phase,phase,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (d:Site h) * twice h

theorem phase_next (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    phase d c (z+1) i = phase d c z i - 1 := by
  rw [phase,phase,Nat.cast_succ]; abel

theorem phase_pred (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    phase d c z (i-1) = phase d c z (last i) + d := by
  rw [phase_last,phase,phase,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem phase_after (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    phase d c z (last (i+1)) = phase d c z i - d := by
  rw [phase_last,phase,phase,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem wait_eq (e : phase d c z i = (n : Site h)) (hn : n < period h) :
    wait d c z i = n := by rw [wait,e,ZMod.val_natCast_of_lt hn]

theorem wait_before (e : phase d c z i = -(n : Site h)) (hp : 0 < n) (hn : n ≤ period h) :
    wait d c z i = (period h:ℤ) - n := by
  have he : phase d c z i = ↑(period h-n) := by
    rw [Nat.cast_sub hn,ZMod.natCast_self,e,zero_sub]
  rw [wait_eq he (by omega)]
  omega

end FracDenom.OddPal
