/-
The lower of the two prices works unless twice the target
fold must be exactly on the fractional line.
-/
import FracDenom.AtomRound

namespace FracDenom.Atoms
open Swing Rings

variable {s t : ℕ}

theorem tail (ht : 0 < t) (h : 2 ≤ down t s) : up t s ≤ 2*down t s := by
  have hn := (window t s).2
  have ha := Nat.mul_le_mul_left (down t s+1) (show 3*(7*t+1) ≤ 4*(7*t-1) by omega)
  have hb := Nat.mul_le_mul_left (7*t-1) (show 4*(down t s+1) ≤ 3*(2*down t s) by omega)
  apply (rounded (by omega : 0 < 7*t-1)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  calc
    _ ≤ 3*((7*t+1)*(down t s+1)) := Nat.mul_le_mul_left 3 hn.le
    _ = (down t s+1)*(3*(7*t+1)) := by ring
    _ ≤ (down t s+1)*(4*(7*t-1)) := ha
    _ = (7*t-1)*(4*(down t s+1)) := by ring
    _ ≤ (7*t-1)*(3*(2*down t s)) := hb
    _ = _ := by ring

theorem peak (ht : 0 < t) :
    small t t = 8*t+2 ∧ full t t = 11*t+2 := by
  have hl : up t t = 2 := ceil_eq (by omega) (by omega) (by omega)
  have he : down t t = 0 := Nat.div_eq_of_lt (by omega)
  have := values ht t
  omega

theorem before (ht : 0 < t) (h : s < t) :
    small t s ≤ 8*s+1 ∧ full t s ≤ 11*s+1 := by
  have he : up t s ≤ 1 := (rounded (by omega : 0 < 7*t-1)).mpr (by omega)
  have := values ht s
  omega

theorem after (ht : 0 < t) (h : t < s) :
    small t s ≤ 8*s + (if s = 2*t then 1 else 0) ∧ full t s ≤ 11*s := by
  have hh := values ht s
  by_cases hu : 2 ≤ down t s
  · have := tail ht hu
    split <;> omega
  have hb : 1 ≤ down t s :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
  have he : down t s = 1 := by omega
  have hl := (window t s).2
  rw [he] at hl
  split
  · have ha : up t s ≤ 3 := (rounded (by omega : 0 < 7*t-1)).mpr (by omega)
    omega
  have ha : up t s ≤ 2 := (rounded (by omega : 0 < 7*t-1)).mpr (by omega)
  omega

theorem zero (ht : 0 < t) : small t 0 = 0 ∧ full t 0 = 0 := by
  have he : up t 0 ≤ 0 := (rounded (by omega : 0 < 7*t-1)).mpr (by simp)
  have := values ht 0
  omega

end FracDenom.Atoms
