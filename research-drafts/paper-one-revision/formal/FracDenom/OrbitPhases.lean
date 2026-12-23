/-
Phase advances for a circular frame. The time between consecutive losses is length p d.
-/
import FracDenom.OrbitBase

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}


def last (i : Site p) := i+p.h-1
def phase (d : ℕ) (c : Site p) (z : ℕ) (i : Site p) := -(p.n:Site p)*d*i+c-z
def wait (d : ℕ) (c : Site p) (z : ℕ) (i : Site p) : ℤ := (phase d c z i).val

theorem cast_offset (p : Band) (d : ℕ) :
    (offset p d : Site p) = d - (p.n:Site p)*d := by
  rw [offset,Nat.cast_sub (by have := length_lt p d; omega),Nat.cast_add,ZMod.natCast_self,
    zero_add,length,ZMod.natCast_mod,Nat.cast_mul]

theorem phase_last (d : ℕ) (c : Site p) (z : ℕ) (i : Site p) :
    phase d c z (last i) = phase d c z i - ↑(offset p d) := by
  rw [last,phase,phase,cast_offset]
  linear_combination -(d:Site p) * p.mod_q

theorem phase_next (d : ℕ) (c : Site p) (z : ℕ) (i : Site p) :
    phase d c (z+1) i = phase d c z i - 1 := by
  rw [phase,phase,Nat.cast_succ]; abel

theorem phase_pred (d : ℕ) (c : Site p) (z : ℕ) (i : Site p) :
    phase d c z (i-1) = phase d c z (last i) + d := by
  rw [phase_last,phase,phase,cast_offset]; ring

theorem wait_eq (e : phase d c z i = (n : Site p)) (hn : n < p.q) :
    wait d c z i = n := by rw [wait,e,ZMod.val_natCast_of_lt hn]

theorem wait_before (e : phase d c z i = -(n : Site p)) (hp : 0 < n) (hn : n ≤ p.q) :
    wait d c z i = (p.q:ℤ) - n := by
  have he : phase d c z i = ↑(p.q-n) := by
    rw [Nat.cast_sub hn,ZMod.natCast_self,e,zero_sub]
  rw [wait_eq he (by omega)]
  omega

end FracDenom.Orbit
