/-
Adjacent frame positions see adjacent values of the short odd cycle.
-/
import FracDenom.ClockRoll

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}

def Near (x y : Site m) := y = x + m ∨ x = y + m

theorem Near.symm {x y : Site m} (v : Near x y) : Near y x := Or.symm v

def Maps (L : Site h → Site m) := ∀ i, Near (L i) (L (i+h))

theorem phase_far (d : ℕ) (c : Site h) (z : ℕ) (i : Site h) :
    phase d c z (i+h) = phase d c z i - d := by
  unfold phase
  linear_combination d * twice h

theorem phase_dist (s : Pace h d) (c : Site h) (z : ℕ) (i : Site h) :
    (phase d c z (i+h)).val + d = (phase d c z i).val ∨
    (phase d c z (i+h)).val + d = (phase d c z i).val + period h := by
  have hs := s.room
  have ht := ZMod.val_lt (phase d c z i)
  rw [phase_far]
  by_cases he : d ≤ (phase d c z i).val
  · left
    rw [show phase d c z i - d = ↑((phase d c z i).val - d) by
      rw [Nat.cast_sub he,ZMod.natCast_zmod_val],ZMod.val_natCast_of_lt (by omega)]
    omega
  right
  rw [show phase d c z i - d = ↑((phase d c z i).val + period h - d) by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero],
    ZMod.val_natCast_of_lt (by omega)]
  omega

theorem Speed.maps (s : Speed h m d u) (b : Site m) (c : Site h) (z : ℕ) :
    Maps (roll u b d c z) := by
  intro i
  unfold Near roll
  rcases phase_dist s.toPace c z i with hv|hv
  · left
    rw [← hv,Nat.cast_add]
    linear_combination -s.half
  right
  have he := congrArg (Nat.cast : ℕ → Site m) hv
  simp only [Nat.cast_add] at he
  linear_combination -u * he - s.step - (twice m) + s.half

theorem Speed.frequency (s : Speed h m d u) (b : Site m) (c : Site h) (r : ℕ)
    (i : Site h) (t : Site m → ℕ) :
    ∑ z ∈ range (period h * period m), t (roll u b d c (r+z) i) =
      period h * ∑ x, t x := by
  have decomp (f : ℕ → ℕ) (k : ℕ) :
      ∑ z ∈ range (period h * k), f z =
      ∑ y ∈ range k, ∑ z ∈ range (period h), f (z+y*period h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      simp only [mul_comm (period h) k,add_comm (k*period h)]
  rw [decomp,sum_comm]
  have hh (z : ℕ) :
      ∑ y ∈ range (period m), t (roll u b d c (r+(z+y*period h)) i) = ∑ x, t x := by
    refine sum_bij' (fun y _ => roll u b d c (r+z) i + y)
      (fun x _ => (x-roll u b d c (r+z) i).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_range.mpr (ZMod.val_lt _)
    · exact fun y hy => by rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (mem_range.mp hy)]
    · exact fun _ _ => by rw [ZMod.natCast_zmod_val,add_sub_cancel]
    exact fun _ _ => by rw [← add_assoc,s.laps]
  simp_rw [hh]
  rw [sum_const,card_range,smul_eq_mul]

end FracDenom.OddPal
