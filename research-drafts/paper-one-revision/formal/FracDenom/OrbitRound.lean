/-
Integer lifts of the rotations. Changing the origin z allows all phases.
-/
import FracDenom.OrbitBase

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings (arc self_mem mem_arc)
variable {q h n m i j z : ℕ}


def scale (q n z i : ℕ) := (n*i+z+(q-1))/q

theorem scale_bounds (hq : 0 < q) (n z i : ℕ) :
    n*i+z ≤ q*scale q n z i ∧ q*scale q n z i < n*i+z+q := by
  unfold scale
  have hl := Nat.div_add_mod (n*i+z+(q-1)) q
  have hv := Nat.mod_lt (n*i+z+(q-1)) hq
  omega

theorem scale_wait [NeZero q] (n z i : ℕ) :
    q*scale q n z i = n*i+z+(-(n:ZMod q)*i-z).val := by
  have hh := scale_bounds (NeZero.pos q) n z i
  have he : (↑(q*scale q n z i-(n*i+z)) : ZMod q) = -(n:ZMod q)*i-z := by
    rw [Nat.cast_sub hh.1,Nat.cast_mul,ZMod.natCast_self,zero_mul,Nat.cast_add,Nat.cast_mul]
    ring
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega)] at hv
  omega

theorem scale_shift (hq : 0 < q) (n z i : ℕ) :
    scale q n z (i+q) = scale q n z i + n := by
  rw [scale,scale,mul_add,add_right_comm (n*i),add_right_comm _ (n*q),mul_comm n q,
    Nat.add_mul_div_left _ _ hq]

theorem scale_rise (hq : 0 < q) (he : q*m ≤ n*h) (hi : i+h ≤ j) (z : ℕ) :
    scale q n z i + m ≤ scale q n z j := by
  have ha := scale_bounds hq n z i
  have hb := scale_bounds hq n z j
  have hv := Nat.mul_le_mul_left n hi
  rw [mul_add] at hv
  by_contra! h
  have hh := Nat.mul_le_mul_left q h
  rw [Nat.mul_succ,mul_add q (scale q n z i)] at hh
  omega

theorem scale_start (hq : 0 < q) (n : ℕ) : scale q n 0 0 = 0 := by
  have ht := scale_bounds hq n 0 0
  simp at ht
  exact Nat.eq_zero_of_not_pos fun h => (Nat.le_mul_of_pos_right q h).not_gt ht

end FracDenom.Orbit
