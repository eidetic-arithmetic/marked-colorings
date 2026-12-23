/-
Integrate the trace along a list of coordinate moves. Swapping
two consecutive moves preserves the integral.
-/
import FracDenom.PentagonWinding

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} [DecidableEq I] {F : (I → ℕ) → State}
    {x N : I → ℕ} {u v : List I}

def along (i : I) (a : ℕ) (j : I) := if i = j then a else 0

def Grid (F : (I → ℕ) → State) := ∀ x i, next (F x) (F (x + along i 1))

def run (F : (I → ℕ) → State) (x : I → ℕ) : List I → ℤ
  | [] => 0
  | i::u => delta (F x) (F (x+along i 1)) + run F (x+along i 1) u

def endAt (u : List I) (j : I) := u.count j

theorem end_cons (i : I) (u : List I) : endAt (i::u) = along i 1 + endAt u := by
  funext j
  simp [endAt,along,List.count_cons,add_comm]

theorem end_add (u v : List I) : endAt (u++v) = endAt u + endAt v := by
  funext j; simp [endAt]

theorem join (F : (I → ℕ) → State) (x : I → ℕ) (u v : List I) :
    run F x (u++v) = run F x u + run F (x+endAt u) v := by
  induction u generalizing x with
  | nil => simp [run,show endAt ([]:List I) = 0 by funext; simp [endAt]]
  | cons i u ih => simp [run,ih,end_cons,add_assoc]

theorem path_code (F : (I → ℕ) → State) (x : I → ℕ) (u : List I) :
    run F x u % 10 = (code (F (x+endAt u))-code (F x))%10 := by
  induction u generalizing x with
  | nil => simp [run,show endAt ([]:List I) = 0 by funext; simp [endAt]]
  | cons i u ih =>
    rw [run,end_cons,← add_assoc,delta]
    have := ih (x+along i 1)
    omega

theorem route (d : Grid F) (e : u.Perm v) (x : I → ℕ) : run F x u = run F x v := by
  induction e generalizing x with
  | nil => rfl
  | cons i e ih => rw [run,run,ih]
  | swap i j u =>
    have he : x+along i 1+along j 1 = x+along j 1+along i 1 := add_right_comm ..
    have hv := d (x+along i 1) j
    rw [he] at hv
    have := square (d x j) hv (d x i) (d _ i)
    simp only [run,he]
    omega
  | trans _ _ ih hi => exact (ih x).trans (hi x)

end FracDenom.Pentagon
