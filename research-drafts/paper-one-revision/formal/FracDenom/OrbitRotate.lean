/-
A single position advances, and every position visits all windows equally often.
-/
import FracDenom.OrbitRoll

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)

theorem roll_step (he : timing z i ≠ 0) :
    pivot p (z+1) i = pivot p z i := by
  have ht := ZMod.val_lt (timing z i)
  have hn : 0 < (timing z i).val := Nat.pos_of_ne_zero (by
    intro e; apply he; rw [← ZMod.natCast_zmod_val (timing z i),e,Nat.cast_zero])
  have hv := wait_right (ZMod.natCast_zmod_val (timing z i)).symm hn ht
  unfold wait at hv
  have hu : z+1+(timing (z+1) i).val = z+(timing z i).val := by
    unfold timing at *
    omega
  apply p.sec
  dsimp only
  rw [pivot_eq,pivot_eq,← Nat.cast_add,hu,Nat.cast_add]

def focus (p : Band) (z : ℕ) : Site p := -((p.h:Site p)*z)-1

theorem at_focus (p : Band) (z : ℕ) : timing z (focus p z) = 0 := by
  rw [timing,phase,focus,Nat.cast_one,mul_one]
  linear_combination (z:Site p)*p.mod_q

theorem solo (z : ℕ) (i : Site p) (hi : i ≠ focus p z) :
    pivot p z i = pivot p (z+1) i := by
  apply (roll_step _).symm
  intro e
  apply hi
  unfold timing phase focus at *
  rw [Nat.cast_one,mul_one] at e
  linear_combination -(p.h:Site p) * e - (i+1)*p.mod_q

theorem frequency (r : ℕ) (i : Site p) (t : Color p → ℕ) :
    ∑ z ∈ range (p.q * p.n), t (pivot p (r+z) i) = p.q * ∑ x, t x := by

  have decomp (f : ℕ → ℕ) (k : ℕ) :
      ∑ z ∈ range (p.q * k), f z =
      ∑ y ∈ range k, ∑ z ∈ range (p.q), f (z+y*p.q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      simp only [mul_comm (p.q) k,add_comm (k*p.q)]
  rw [decomp,sum_comm]
  have hh (z : ℕ) :
      ∑ y ∈ range p.n, t (pivot p (r+(z+y*p.q)) i) = ∑ x, t x := by
    refine sum_bij' (fun y _ => pivot p (r+z) i + y)
      (fun x _ => (x-pivot p (r+z) i).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_range.mpr (ZMod.val_lt _)
    · exact fun y hy => by rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (mem_range.mp hy)]
    · exact fun _ _ => by rw [ZMod.natCast_zmod_val,add_sub_cancel]
    exact fun _ _ => by rw [← add_assoc,pivot_laps]
  simp_rw [hh]
  rw [sum_const,card_range,smul_eq_mul]

end FracDenom.Orbit
