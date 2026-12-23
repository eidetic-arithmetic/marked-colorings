/-
Integrate the trace along a list of coordinate moves. Swapping
two consecutive moves preserves the integral.
-/
import FracDenom.ClockShift

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {H : ℕ} {I : Type} [DecidableEq I] {F : (I → ℕ) → Site H}
    {x N : I → ℕ} {u v : List I}

def along (i : I) (a : ℕ) (j : I) := if i = j then a else 0

structure Grid (F : (I → ℕ) → Site H) : Prop where
  wide : 3 ≤ H
  move : ∀ x i, -1 ≤ jump (F x) (F (x + along i 1)) ∧ jump (F x) (F (x + along i 1)) ≤ 1

noncomputable def run (F : (I → ℕ) → Site H) (x : I → ℕ) : List I → ℤ
  | [] => 0
  | i::u => jump (F x) (F (x+along i 1)) + run F (x+along i 1) u

def endAt (u : List I) (j : I) := u.count j

theorem end_cons (i : I) (u : List I) : endAt (i::u) = along i 1 + endAt u := by
  funext j
  simp [endAt,along,List.count_cons,add_comm]

theorem end_add (u v : List I) : endAt (u++v) = endAt u + endAt v := by
  funext j; simp [endAt]

theorem join (F : (I → ℕ) → Site H) (x : I → ℕ) (u v : List I) :
    run F x (u++v) = run F x u + run F (x+endAt u) v := by
  induction u generalizing x with
  | nil => simp [run,show endAt ([]:List I) = 0 by funext; simp [endAt]]
  | cons i u ih => simp [run,ih,end_cons,add_assoc]

theorem path_code (F : (I → ℕ) → Site H) (x : I → ℕ) (u : List I) :
    (run F x u : Site H) = F (x+endAt u)-F x := by
  induction u generalizing x with
  | nil => simp [run,show endAt ([]:List I) = 0 by funext; simp [endAt]]
  | cons i u ih =>
    rw [run,end_cons,← add_assoc,Int.cast_add,jump_cast,ih]; abel

theorem route (d : Grid F) (e : u.Perm v) (x : I → ℕ) : run F x u = run F x v := by
  induction e generalizing x with
  | nil => rfl
  | cons i e ih => rw [run,run,ih]
  | swap i j u =>
    have he : x+along i 1+along j 1 = x+along j 1+along i 1 := add_right_comm ..
    have hv := d.move (x+along i 1) j
    rw [he] at hv
    have hu := d.move x i
    have ht := d.move (x+along j 1) i
    have := square d.wide (d.move x j) hv (by exact ⟨by omega,by omega⟩ :
      -2 ≤ jump (F x) (F (x+along i 1)) ∧ jump (F x) (F (x+along i 1)) ≤ 2)
      ⟨by omega,by omega⟩
    simp only [run,he]
    omega
  | trans _ _ ih hi => exact (ih x).trans (hi x)

end FracDenom.OddPal
