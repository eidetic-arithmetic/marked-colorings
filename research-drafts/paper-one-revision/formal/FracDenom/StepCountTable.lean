/-
The six arithmetic regimes for the maximum at a fixed denominator.
-/
import FracDenom.StepCountBounds

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def level (d : ℕ) :=
  if d%2 ≠ 0 then 2
  else if d%3 ≠ 0 then 3
  else if d%4 = 0 then 4
  else if d%5 ≠ 0 then 5
  else if d%7 ≠ 0 ∧ d ≠ 90 then 7
  else 8

def bonus (d B : ℕ) :=
  if B = 5 then (if d%5 = 3 then 1 else 0)
  else if B = 7 then (if d%7 = 4 then 1 else if d%7 = 5 then 2 else 0)
  else if B = 8 then (if d%8 = 2 then 2 else 1)
  else 0

def target (d B : ℕ) := d/B + bonus d B
def maximum (d : ℕ) := target d (level d)

theorem levels (d : ℕ) :
    (level d = 2 ∧ d%2 ≠ 0) ∨
    (level d = 3 ∧ d%2 = 0 ∧ d%3 ≠ 0) ∨
    (level d = 4 ∧ d%3 = 0 ∧ d%4 = 0) ∨
    (level d = 5 ∧ d%12 = 6 ∧ d%5 ≠ 0) ∨
    (level d = 7 ∧ d%60 = 30 ∧ d%7 ≠ 0 ∧ d ≠ 90) ∨
    (level d = 8 ∧ (d%420 = 210 ∨ d = 90)) := by
  unfold level
  split_ifs <;> simp <;> omega

theorem limits (d : ℕ) : 2 ≤ level d ∧ level d ≤ 8 := by
  unfold level
  split_ifs <;> simp

theorem baseline (d B : ℕ) : d/B ≤ target d B := Nat.le_add_right ..

theorem eighth (d : ℕ) : d/8 ≤ maximum d :=
  (Nat.div_le_div_left (limits d).2 (by have := limits d; omega)).trans (baseline ..)

end FracDenom.StepCount
