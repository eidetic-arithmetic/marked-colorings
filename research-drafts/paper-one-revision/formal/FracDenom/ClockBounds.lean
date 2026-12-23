/-
At an end move exactly one directional inequality is sharp.
The defect is recorded by the equality case.
-/
import FracDenom.ClockCharges

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}

theorem waits_front (p : Pace h d) (e : phase d c z (j-1) = 0) :
    wait d c z (last (j-1)) = (period h:ℤ)-3*d ∧
    wait d c (z+1) (last (j-1)) = (period h:ℤ)-3*d-1 ∧
    wait d c z (last j) = (period h:ℤ)-d ∧
    wait d c (z+1) (last j) = (period h:ℤ)-d-1 := by
  have hd := p.pos
  have hl := p.room
  have hx : phase d c z (last (j-1)) = -↑(3*d:ℕ) := by rw [phase_last,e,zero_sub]
  have hy : phase d c z (last j) = -(d:Site h) := by
    rw [phase_pred] at e; exact eq_neg_of_add_eq_zero_left e
  exact ⟨by simpa using wait_before hx (by omega) hl.le,
    by simpa using wait_left hx hl,wait_before hy hd (by omega),wait_left hy (by omega)⟩

theorem front_moves (p : Pace h d) (e : phase d c z (j-1) = 0) :
    Charged d c z (short j) (full (j-1)) ∧ Charged d c z (full (j-1)) (short j) := by
  have h₁ := wait_zero e
  have h₂ := waits_front p e
  have h₃ : 0 < h := by have := p.wide; omega
  have h₄ := p.room
  simp only [Charged,negCost,posCost,balance,anchor,jump_out h₃,jump_in h₃,mul_neg,
    mul_one,W,C,D,defect,zero_mul,one_mul]
  omega

theorem Change.cost (m : Change a b i) (p : Pace h d) (e : phase d c z i = 0) :
    Charged d c z a b := by
  cases m with
  | stay => exact hold ..
  | end_out => exact (end_moves p e).1
  | front_in => exact (front_moves p e).1
  | front_out => exact (front_moves p e).2
  | end_in => exact (end_moves p e).2
  | remove j _ => exact (interior e j).1
  | replace j _ => exact (interior e j).2

def Walk (d : ℕ) (c : Site h) (T : ℕ → Trace h) :=
  ∀ z, ∃ i, Change (T z) (T (z+1)) i ∧ phase d c z i = 0

theorem Walk.bounds {T : ℕ → Trace h} (w : Walk d c T) (p : Pace h d) (z : ℕ) :
    Charged d c z (T z) (T (z+1)) := by
  obtain ⟨i,hi,he⟩ := w z
  exact hi.cost p he

end FracDenom.OddPal
