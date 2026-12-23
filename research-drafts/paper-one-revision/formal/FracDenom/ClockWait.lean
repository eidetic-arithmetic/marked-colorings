/-
A waiting time decreases by one, or resets at the current
site. The end of an interval and its predecessor are synchronized.
-/
import FracDenom.ClockPhases

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}

theorem wait_bounds (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    0 ≤ wait d c z i ∧ wait d c z i < period h := by
  unfold wait
  exact ⟨by omega,by exact_mod_cast ZMod.val_lt _⟩

theorem wait_zero (e : phase d c z i = 0) :
    wait d c z i = 0 ∧ wait d c (z+1) i = (period h:ℤ)-1 := by
  refine ⟨by simp [wait,e],?_⟩
  have he : phase d c (z+1) i = -((1:ℕ):Site h) := by rw [phase_next,e,zero_sub,Nat.cast_one]
  simpa using wait_before he (by decide) (by unfold period; omega)

theorem wait_step (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    wait d c z i ≤ wait d c (z+1) i + 1 := by
  by_cases he : (phase d c z i).val = 0
  · unfold wait; omega
  have hv := ZMod.val_lt (phase d c z i)
  have hu : phase d c (z+1) i = ↑((phase d c z i).val - 1) := by
    rw [phase_next,Nat.cast_sub (by omega),ZMod.natCast_zmod_val,Nat.cast_one]
  rw [wait_eq hu (by omega),wait]
  omega

theorem wait_right (e : phase d c z i = (n : Site h)) (hp : 0 < n) (hl : n < period h) :
    wait d c (z+1) i = (n:ℤ)-1 := by
  have he : phase d c (z+1) i = ↑(n-1) := by
    rw [phase_next,e,Nat.cast_sub hp,Nat.cast_one]
  rw [wait_eq he (by omega)]
  omega

theorem wait_left (e : phase d c z i = -(n : Site h)) (hl : n < period h) :
    wait d c (z+1) i = (period h:ℤ)-n-1 := by
  have he : phase d c (z+1) i = -↑(n+1) := by
    rw [phase_next,e,Nat.cast_succ]; abel
  rw [wait_before he (by omega) (by omega)]
  omega

theorem waits_end (a : Pace h d) (e : phase d c z (last i) = 0) :
    wait d c z i = (3*d:ℕ) ∧ wait d c (z+1) i = (3*d:ℕ)-1 ∧
    wait d c z (i-1) = d ∧ wait d c (z+1) (i-1) = (d:ℤ)-1 := by
  have hd := a.pos
  have hl := a.room
  have hx := sub_eq_zero.mp ((phase_last d c z i).symm.trans e)
  have hy : phase d c z (i-1) = d := by rw [phase_pred,e,zero_add]
  exact ⟨wait_eq hx hl,wait_right hx (by omega) hl,wait_eq hy (by omega),
    wait_right hy hd (by omega)⟩

end FracDenom.OddPal
