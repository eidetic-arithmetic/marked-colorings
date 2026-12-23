/-
A uniform motion of short odd cycles. The same formula handles the active letters and the additional factor.
-/
import FracDenom.ClockVisits

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}

structure Speed (h m d : ℕ) (u : Site m) : Prop extends Pace h d where
  length : h = m+d
  step : u*period h = 1

theorem Speed.small (s : Speed h m d u) : 0 < m := by
  have ht := s.length
  have hr := s.room
  unfold period at hr
  have hh := s.wide
  omega

theorem Speed.twice_step (s : Speed h m d u) : 2*(u*d) = 1 := by
  have he : period h = period m + 2*d := by have := s.length; unfold period; omega
  have ht := s.step
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_two,ZMod.natCast_self,zero_add] at ht
  linear_combination ht

theorem Speed.half (s : Speed h m d u) : u*d = -m := by
  have hv := s.twice_step
  linear_combination (u*d) * twice m - (m:Site m) * hv

def roll (u b : Site m) (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) : Site m :=
  b + u*(z+(phase d c z i).val)

theorem Speed.rotation (s : Speed h m d u) (b : Site m) (c : Site h) (z : ℕ) (i : Site h) :
    roll u b d c (z+period m) i = roll u b d c z (i+1) := by
  have he : period m + 2*d = period h := by have := s.length; unfold period; omega
  have ht : (↑(period m) : Site h) + 2*d = 0 := by
    rw [← Nat.cast_two,← Nat.cast_mul,← Nat.cast_add,he,ZMod.natCast_self]
  have hp : phase d c (z+period m) i = phase d c z (i+1) := by
    unfold phase
    rw [Nat.cast_add]
    linear_combination -ht
  rw [roll,roll,hp,Nat.cast_add,ZMod.natCast_self,add_zero]

theorem Speed.lap (s : Speed h m d u) (b : Site m) (c : Site h) (z : ℕ) (i : Site h) :
    roll u b d c (z+period h) i = roll u b d c z i + 1 := by
  have ht : phase d c (z+period h) i = phase d c z i := by
    rw [phase,phase,Nat.cast_add,ZMod.natCast_self,add_zero]
  rw [roll,roll,ht,Nat.cast_add,mul_add,mul_add,s.step]; ring

theorem Speed.laps (s : Speed h m d u) (b : Site m) (c : Site h) (z n : ℕ) (i : Site h) :
    roll u b d c (z+n*period h) i = roll u b d c z i + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← add_assoc,s.lap,ih,Nat.cast_succ,add_assoc]

theorem Speed.closed (s : Speed h m d u) (b : Site m) (c : Site h) (z : ℕ) (i : Site h) :
    roll u b d c (z+period h*period m) i = roll u b d c z i := by
  rw [mul_comm (period h),s.laps,ZMod.natCast_self,add_zero]

theorem roll_step (he : phase d c z i ≠ 0) (u b : Site m) :
    roll u b d c (z+1) i = roll u b d c z i := by
  have ht := ZMod.val_lt (phase d c z i)
  have hn : 0 < (phase d c z i).val := Nat.pos_of_ne_zero (by
    intro e; apply he; rw [← ZMod.natCast_zmod_val (phase d c z i),e,Nat.cast_zero])
  have hv := wait_right (ZMod.natCast_zmod_val (phase d c z i)).symm hn ht
  unfold wait at hv
  have hu : z+1+(phase d c (z+1) i).val = z+(phase d c z i).val := by omega
  rw [roll,roll,← Nat.cast_add,hu,Nat.cast_add]

end FracDenom.OddPal
