/-
The missed limit at two and the three first changes of the rounded extension at 28/9.
-/
import FracDenom.LimitsOverlay

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings (roundUp rounded)

variable {n k d : ℕ}
open Tripling (Slot cost Miss Above)


def atTwo (t : ℕ) := if t = 0 then 0 else 2*t+1

theorem local_two : LocalPrice atTwo := by
  intro L
  let q := L+1
  have hq : 0 < q := Nat.succ_pos _
  refine ⟨_,Price.round hq (Nat.lt_succ_self (2*q)),fun t ht => ?_⟩
  rw [atTwo]
  split
  · rename_i he
    subst t
    exact Nat.eq_zero_of_le_zero ((rounded hq).mpr (by simp))
  rename_i e
  apply ceil_eq hq
  · unfold q; nlinarith
  have : 0 < t := by omega
  nlinarith

theorem misses_two : ¬∃ q, Best atTwo q := by
  rintro ⟨q,hp,h⟩
  have e := h (q+1)
  rw [atTwo,ite_eq_right hp.ne',atTwo,ite_eq_right (Nat.succ_ne_zero _)] at e
  nlinarith

theorem figure (ht : 0 < t) :
    misses 9 t = 3*t + (3 - (t-1)%3) ∧
    lift (misses 9) 28 9 t = 3*t + max (3 - (t-1)%3) ((t+8)/9) ∧
    (misses 9 t < lift (misses 9) 28 9 t ↔
      (t%3 = 0 ∧ 12 ≤ t) ∨ (t%3 = 2 ∧ 20 ≤ t) ∨ (t%3 = 1 ∧ 28 ≤ t)) := by
  have v : roundUp 28 9 t = 3*t+(t+8)/9 := by
    rw [roundUp,show 28*t+(9-1) = t+8+9*(3*t) by omega,Nat.add_mul_div_left _ _ (by decide),
      add_comm]
  simp only [lift,misses,ite_eq_right ht.ne',cost,v]
  have e : (t-1)%3 = 0 ∨ (t-1)%3 = 1 ∨ (t-1)%3 = 2 := by omega
  rcases e with e|e|e <;> omega

end FracDenom.Limits
