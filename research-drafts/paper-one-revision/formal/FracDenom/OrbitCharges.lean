/-
Costs of the two possible orientations. A hold or an
excursion into a trace with an interior hole cannot save time.
-/
import FracDenom.OrbitStates

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}

def negCost (d : ℕ) (c : Site p) (z : ℕ) (a b : Trace p) : ℤ :=
  1 + (length p d:ℤ)*jump (anchor a) (anchor b) + C d c (z+1) b - C d c z a

def posCost (d : ℕ) (c : Site p) (z : ℕ) (a b : Trace p) : ℤ :=
  1 - (2*(p.q:ℤ)-length p d)*jump (anchor a) (anchor b) + D d c (z+1) b - D d c z a

def balance (d : ℕ) (c : Site p) (z : ℕ) (a b : Trace p) : ℤ :=
  W d c (z+1) b - W d c z a + defect a + d*jump (anchor a) (anchor b)

def Charged (d : ℕ) (c : Site p) (z : ℕ) (a b : Trace p) :=
  0 ≤ negCost d c z a b ∧ 0 ≤ posCost d c z a b ∧
    (negCost d c z a b = 0 → balance d c z a b = 0)

theorem hold (d : ℕ) (c : Site p) (z : ℕ) (a : Trace p) : Charged d c z a a := by
  have hh := wait_step d c z
  cases a with
  | full j =>
    specialize hh j
    have hl := wait_step d c z (last j)
    simp only [Charged,negCost,posCost,balance,jump_stay,mul_zero,W,C,D,defect,zero_mul]
    omega
  | short j =>
    specialize hh (j-1)
    have hl := wait_step d c z (last j)
    simp only [Charged,negCost,posCost,balance,jump_stay,mul_zero,W,C,D,defect,one_mul]
    omega
  | dent j u =>
    specialize hh u
    simp only [Charged,negCost,posCost,balance,jump_stay,mul_zero,W,C,D,defect,one_mul]
    omega

theorem interior (e : phase d c z i = 0) (j : Site p) :
    Charged d c z (full j) (dent j i) ∧ Charged d c z (dent j i) (full j) := by
  obtain ⟨hw,hz⟩ := wait_zero e
  have h₁ := wait_bounds d c z j
  have h₂ := wait_bounds d c z (last j)
  have h₃ := wait_bounds d c (z+1) j
  have h₄ := wait_bounds d c (z+1) (last j)
  simp only [Charged,negCost,posCost,anchor,jump_stay,mul_zero,C,D]
  omega

theorem end_moves (v : Pace p d) (e : phase d c z (last j) = 0) :
    Charged d c z (full j) (short j) ∧ Charged d c z (short j) (full j) := by
  have h₁ := wait_zero e
  have h₂ := waits_end v e
  have h₃ := v.room
  have := length_lt p d
  simp only [Charged,negCost,posCost,balance,anchor,jump_stay,mul_zero,W,C,D,defect,
    zero_mul,one_mul]
  omega

end FracDenom.Orbit
