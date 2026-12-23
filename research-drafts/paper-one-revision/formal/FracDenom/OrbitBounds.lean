/-
At an end move exactly one directional inequality is sharp.
The defect is recorded by the equality case.
-/
import FracDenom.OrbitCharges

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}

theorem waits_front (v : Pace p d) (e : phase d c z (j-1) = 0) :
    wait d c z (last (j-1)) = (p.q:ℤ)-↑(offset p d) ∧
    wait d c (z+1) (last (j-1)) = (p.q:ℤ)-↑(offset p d)-1 ∧
    wait d c z (last j) = (p.q:ℤ)-d ∧
    wait d c (z+1) (last j) = (p.q:ℤ)-d-1 := by
  have hd := v.pos
  have hl := v.offset_lt
  have := length_lt p d
  have := v.room
  have hp : 0 < offset p d := by unfold offset; omega
  have hx : phase d c z (last (j-1)) = -↑(offset p d) := by rw [phase_last,e,zero_sub]
  have hy : phase d c z (last j) = -(d:Site p) := by
    rw [phase_pred] at e; exact eq_neg_of_add_eq_zero_left e
  exact ⟨wait_before hx hp hl.le,
    wait_left hx hl,wait_before hy hd (by omega),wait_left hy (by omega)⟩

theorem front_moves (v : Pace p d) (e : phase d c z (j-1) = 0) :
    Charged d c z (short j) (full (j-1)) ∧ Charged d c z (full (j-1)) (short j) := by
  have h₁ := wait_zero e
  have h₂ := waits_front v e
  have h₃ : 0 < p.h := p.left.den
  have h₄ := v.room
  have := length_lt p d
  have hs : (offset p d:ℤ) = p.q + (d:ℤ) - length p d := by unfold offset; omega
  simp only [Charged,negCost,posCost,balance,anchor,jump_out h₃,jump_in h₃,mul_neg,
    mul_one,W,C,D,defect,zero_mul,one_mul]
  omega

theorem Change.cost (m : Change a b i) (v : Pace p d) (e : phase d c z i = 0) :
    Charged d c z a b := by
  cases m with
  | stay => exact hold ..
  | end_out => exact (end_moves v e).1
  | front_in => exact (front_moves v e).1
  | front_out => exact (front_moves v e).2
  | end_in => exact (end_moves v e).2
  | remove j _ => exact (interior e j).1
  | replace j _ => exact (interior e j).2

def Walk (d : ℕ) (c : Site p) (T : ℕ → Trace p) :=
  ∀ z, ∃ i, Change (T z) (T (z+1)) i ∧ phase d c z i = 0

theorem Walk.bounds {T : ℕ → Trace p} (w : Walk d c T) (v : Pace p d) (z : ℕ) :
    Charged d c z (T z) (T (z+1)) := by
  obtain ⟨i,hi,he⟩ := w z
  exact hi.cost v he

end FracDenom.Orbit
