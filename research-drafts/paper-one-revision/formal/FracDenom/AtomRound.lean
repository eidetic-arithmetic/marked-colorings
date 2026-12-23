/-
The excess in a join of circular graphs can have a single peak
and disappear permanently. The extra copy is needed only when
twice the target must already be tight.
-/
import FracDenom.ElevenRound

namespace FracDenom.Atoms
open Swing Rings

def up (t s : ℕ) := roundUp 7 (7*t-1) s
def down (t s : ℕ) := 7*s/(7*t+1)
def rise (t : ℕ) := roundUp (2*(7*t-1)+7) (7*t-1)
def fall (t : ℕ) := roundUp (3*(7*t+1)-7) (7*t+1)
def small (t s : ℕ) := rise t s + fall t s + fall t s
def full (t s : ℕ) := small t s + fall t s

variable {t s : ℕ}

theorem prices (ht : 0 < t) : Price (small t) ∧ Price (full t) := by
  have ha : Price (rise t) := Price.round (by omega) (by omega)
  have hb : Price (fall t) := Price.round (by omega) (by omega)
  have hh : Price (small t) := (ha.add hb).add hb
  exact ⟨hh,hh.add hb⟩

theorem rise_eq (ht : 0 < t) (s : ℕ) : rise t s = 2*s + up t s := by
  have hp : 0 < 7*t-1 := by omega
  have hl : 7*s ≤ (7*t-1)*up t s := (rounded hp).mp le_rfl
  have hu : (7*t-1)*up t s < 7*s+(7*t-1) := Eleven.below hp 7 s
  apply ceil_eq hp <;> rw [add_mul,mul_add (7*t-1),show 2*(7*t-1)*s = (7*t-1)*(2*s) by ring] <;>
    omega

theorem window (t s : ℕ) : (7*t+1)*down t s ≤ 7*s ∧ 7*s < (7*t+1)*(down t s+1) := by
  refine ⟨Nat.mul_div_le _ _,?_⟩
  rw [mul_comm (7*t+1)]
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)

theorem fall_eq (ht : 0 < t) (s : ℕ) : fall t s + down t s = 3*s := by
  let k := 7*t+1
  have hp : 0 < k := Nat.succ_pos _
  have hx := Nat.mul_le_mul_right s (show 7 ≤ 3*k by unfold k; omega)
  have hl : (3*k-7)*s ≤ k * fall t s := (rounded hp).mp le_rfl
  have hu : k * fall t s < (3*k-7)*s+k := Eleven.below hp (3*k-7) s
  have hh : k * down t s ≤ 7*s ∧ 7*s < k*(down t s+1) := window _ _
  rw [Nat.sub_mul] at hl hu
  rw [Nat.mul_succ] at hh
  rcases lt_trichotomy (fall t s + down t s) (3*s) with h|h|h
  · have hu' := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ,mul_add,show k*(3*s) = 3*k*s by ring] at hu'
    omega
  · exact h
  have hu' := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ,mul_add,show k*(3*s) = 3*k*s by ring] at hu'
  omega

theorem values (ht : 0 < t) (s : ℕ) :
    small t s + 2*down t s = 8*s + up t s ∧
    full t s + 3*down t s = 11*s + up t s := by
  have := fall_eq ht s
  unfold full small
  rw [rise_eq ht]
  omega

end FracDenom.Atoms
