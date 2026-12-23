/-
Arbitrary sums of ceilings. The construction is linear in
the sum of the bit lengths of the denominators.
-/
import FracDenom.QuotaGate

namespace FracDenom.Quota
open Rounded

structure Rate where
  q : ℕ
  x : ℕ
  pos : 0 < q
  bound : x ≤ q

def Rate.bits (r : Rate) := Nat.clog 2 r.q

def total : List Rate → Count
  | [] => fun _ => 0
  | r :: L => fun m => height r.q r.x m + total L m

def length : List Rate → ℕ
  | [] => 0
  | r :: L => 54+90*r.bits + length L

def fits (L : List Rate) (m : ℕ) := total L m ≤ m

theorem bound_sum (L : List Rate) : Cost (fits L) (total L) (length L) := by
  induction L with
  | nil => exact zero _
  | cons r L ih =>
    have h := term (fits (r :: L)) r.pos (show r.x ≤ 3*r.q by have := r.bound; omega)
      (Nat.le_pow_clog (by decide : 1 < 2) _)
    have g := ih.restrict (B := fits (r :: L)) (fun m e => by
      unfold fits at *; simp only [total] at e; omega)
    have u (m) (e : fits (r :: L) m) : height r.q r.x m + total L m ≤ m := e
    refine (h.add g (fun m e => by have := u m e; omega)
      (fun m e => by have := u m e; omega)).grow ?_
    simp only [length,Rate.bits]
    omega

theorem sum_gate (L : List Rate) : Gate (fits L) (length L+2) := cap (bound_sum L)

theorem subadd (L : List Rate) (m k : ℕ) : total L (m+k) ≤ total L m + total L k := by
  induction L with
  | nil => simp [total]
  | cons r L ih =>
    have h : height r.q r.x (m+k) ≤ height r.q r.x m + height r.q r.x k := by
      rw [height_le r.pos,mul_add,mul_add]
      exact Nat.add_le_add (height_range r.pos r.x m).1 (height_range r.pos r.x k).1
    simp only [total]
    omega

theorem fits_add {L : List Rate} {m k : ℕ} (x : fits L m) (y : fits L k) :
    fits L (m+k) := (subadd L m k).trans (Nat.add_le_add x y)

theorem fits_zero (L : List Rate) : fits L 0 := by
  induction L with
  | nil => exact le_rfl
  | cons r L ih =>
    have h : height r.q r.x 0 ≤ 0 := by simp [height_le r.pos]
    unfold fits at *
    simp only [total]
    omega

theorem fits_mul {L : List Rate} {m : ℕ} (h : fits L m) (k : ℕ) : fits L (m*k) := by
  induction k with
  | zero => simpa using fits_zero L
  | succ k ih => rw [Nat.mul_succ]; exact fits_add ih h

def allFit (T : List (List Rate)) (m : ℕ) := ∀ L ∈ T, fits L m

def space : List (List Rate) → ℕ
  | [] => 0
  | L :: T => length L + 3 + space T

theorem family (T : List (List Rate)) : Gate (allFit T) (space T) := by
  induction T with
  | nil =>
    rw [show allFit [] = fun _ => True by funext m; simp [allFit]]
    exact allow
  | cons L T ih =>
    rw [show allFit (L :: T) = fun m => fits L m ∧ allFit T m by funext m; simp [allFit]]
    exact ((sum_gate L).conj ih).grow (by rw [space]; omega)

end FracDenom.Quota
