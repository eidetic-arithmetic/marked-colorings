/-
The instructions for a two-terminal lower bound. The last index
counts new vertices, including all constituents but neither terminal.
-/
import FracDenom.HalfFill

namespace FracDenom.Dyad

inductive Code (a e : ℕ) : ℕ → ℕ → Prop
  | base : Code a e (2*a) 4
  | shift {x y n} : Code a e x n → y = x+a → y ≤ 3*a+e → Code a e y (n+3)
  | series {x y z n m} : Code a e x n → Code a e y m → x+y = z+(3*a+e) →
      Code a e z (n+m+1)
  | half {x y n} : Code a e x n → a ≤ x → a ≤ y → y+2*e ≤ 2*a →
      x+a = 2*y+5*e → Code a e y (n+20)
  | grow {x n m} : Code a e x n → n ≤ m → Code a e x m

variable {x y z a e n m : ℕ}

theorem Code.range (h : Code a e x n) : x ≤ 3*a+e := by
  induction h <;> omega

theorem Code.dec (h : Code a e x n) (hl : e ≤ x) (hh : x ≤ 2*a+e) :
    Code a e (x-e) (n+8) :=
  h.shift (y := x+a) rfl (by omega) |>.series (Code.base (a := a) (e := e)) (by omega)

theorem Code.repeatDec (h : Code a e x n) (t : ℕ)
    (hl : t*e ≤ x) (hh : x ≤ 2*a+e) :
    Code a e (x-t*e) (n+8*t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Nat.succ_mul] at hl ⊢
    rw [← Nat.sub_sub, Nat.mul_succ, ← add_assoc]
    exact (ih (by omega)).dec (by omega) (by omega)

theorem Code.mean (h : Code a e x n) (g : Code a e y m)
    (hx : a ≤ x) (hy : a+e ≤ y) (hX : x ≤ 2*a+e) (hY : y ≤ 2*a+e)
    (hl : a ≤ z) (hh : z+2*e ≤ 2*a) (he : x+y = 2*z+6*e) :
    Code a e z (n+m+27) := by
  have h₁ := h.shift (y := x+a) rfl (by omega)
  have h₂ := g.shift (y := y+a) rfl (by omega)
  have h₃ := h₁.series h₂ (z := x+y-a-e) (by omega)
  exact (h₃.half (by omega) hl hh (by omega)).grow (by omega)

variable {s r b c : ℕ}

def seed (s r b c : ℕ) := 5*s+2*s*b-(16*r+4*r*c)
def digit (s r b c : ℕ) := 5*s+2*s*b-(40*r+4*r*c)

theorem seed_cases (h : 44*r ≤ s) (hb : b ≤ 1) (hc : c ≤ 1) :
    Code (4*s) (4*r) (seed s r b c) 63 := by
  have hj : Code (4*s) (4*r) (2*(4*s)) 4 := .base
  have h₀ := hj.dec (by omega) (by omega)
  have h₁ := h₀.half (y := 6*s-12*r) (by omega) (by omega) (by omega) (by omega)
  have h₂ : Code (4*s) (4*r) (6*s-12*r+4*s*b) 35 := by
    interval_cases b
    · simp only [Nat.mul_zero,add_zero]
      exact h₁.grow (by omega)
    · exact h₁.shift (by omega) (by omega)
  have h₃ : Code (4*s) (4*r) (5*s+2*s*b-16*r) 55 := by
    apply h₂.half <;> interval_cases b <;> simp <;> omega
  unfold seed
  interval_cases c
  · simp only [Nat.mul_zero,add_zero]
    exact h₃.grow (by omega)
  · rw [Nat.mul_one, ← Nat.sub_sub]
    exact h₃.dec (by omega) (by interval_cases b <;> simp <;> omega)

theorem digit_cases (h : 44*r ≤ s) (hb : b ≤ 1) (hc : c ≤ 1) :
    Code (4*s) (4*r) (digit s r b c) 111 := by
  have h₁ := seed_cases h hb hc
  have e₁ : 6*(4*r) ≤ seed s r b c := by unfold seed; interval_cases c <;> simp <;> omega
  have e₂ : seed s r b c ≤ 2*(4*s)+4*r := by unfold seed; interval_cases b <;> simp <;> omega
  have h₂ := h₁.repeatDec 6 e₁ e₂
  rw [show seed s r b c-6*(4*r) = digit s r b c by unfold seed digit; omega] at h₂
  exact h₂

end FracDenom.Dyad
