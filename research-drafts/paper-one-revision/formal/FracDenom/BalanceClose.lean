/-
Close a triangle by one upper comparison. A single change of
anchor turns the resulting upper bound into the desired lower
bound. At every multiple of the prescribed denominator, equality
extends on the original alphabet.
-/
import FracDenom.BalanceMultiply

namespace FracDenom.Balance
open Excess Halves

variable {Ω : Type} [DecidableEq Ω] {m k j d r x y z t : ℕ} {X Y Z : State Ω k}

def closed (d r t : ℕ) := side₁₃ (.high 32) (signal (2^(t+1)) (2*d) r)

def part (d r t : ℕ) := flip (closed d r t)

theorem part_draw (hd : 0 < d) (hr : r < d) (ht : d ≤ 2^t) :
    Draw (part d r t) (115+67*t) := by
  rw [show 115+67*t = 109+67*t+6 by omega]
  exact (small d r hd hr ht).flip

theorem upper_count (hd : 0 < d) (h : (closed d r t).holds false (d*j) X Y Z) :
    meet X Y + r*j ≤ 32*(d*j) := by
  obtain ⟨hz,hs⟩ := h
  change meet X Z ≤ 32*(d*j) at hz
  change 0 ≤ slack (2^(t+1)) (2*d) r (d*j) (meet X Y) (meet X Z) at hs
  have hn : (meet X Z:ℤ)-32*((d*j : ℕ):ℤ) ≤ 0 := by omega
  have he := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℤ) ≤ 2^(t+1)) hn
  have hp : 0 < (d:ℤ) := by exact_mod_cast hd
  suffices (meet X Y : ℤ) + r*j ≤ 32*((d*j : ℕ):ℤ) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hp
  unfold slack at hs
  push_cast at *
  linarith only [hs,he]

theorem part_le (hd : 0 < d) (h : (part d r t).holds false (d*j) X Y Z) :
    (32*d+r)*j ≤ meet X Y := by
  obtain ⟨W,hW,he⟩ := flip_le h
  have hw := upper_count hd hW
  rw [add_mul,mul_assoc]
  omega

theorem part_fill [Fintype Ω] (hn : Fintype.card Ω = 256*(d*j)) (hk : k = 96*(d*j))
    (hr : r < d) (X Y : State Ω k) (hx : meet X Y = (32*d+r)*j) :
    ∃ Z, (part d r t).holds true (d*j) X Y Z := by
  have h := Nat.mul_le_mul_right j hr.le
  rw [add_mul,mul_assoc] at hx
  obtain ⟨Z,_,hz⟩ := neighbor hn hk X Y (v := 32*(d*j)) (by omega) (by omega)
  refine ⟨Z,flip_fill hn hk X Y Z (by omega) ?_⟩
  intro W hw
  refine ⟨hz,?_,?_⟩
  · have hu : (meet X W:ℤ) + r*j = 32*((d*j : ℕ):ℤ) := by
      exact_mod_cast (show meet X W + r*j = 32*(d*j) by omega)
    rw [hz,slack]
    push_cast at *
    linear_combination -2*(d:ℤ)*hu
  unfold band
  omega

end FracDenom.Balance
