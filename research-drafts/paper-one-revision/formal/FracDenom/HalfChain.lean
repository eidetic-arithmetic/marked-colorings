/-
Iterating the exact integer rule. The lower bound propagates
even through overlaps outside the interval used for construction.
-/
import FracDenom.HalfFill

open Finset
namespace FracDenom.Halves
open Excess

variable {Ω : Type} [DecidableEq Ω] {k d a e t u : ℕ}

def chain (d : ℕ) : ℕ → State Ω k → State Ω k → Prop
  | 0, A, B => strong d A B
  | t+1, C, D => ∃ A B, chain d t A B ∧ step d A B C D

theorem low (ht : 0 < t) (C D : State Ω k) (h : chain d t C D) :
    2*k ≤ 3*d := by
  cases t with
  | zero => omega
  | succ t =>
    rw [chain] at h
    obtain ⟨_,_,_,_,_,g⟩ := h
    exact g.excess

theorem propagate (hk : k = 3*a+e) (hd : d = 2*a+e)
    (C D : State Ω k) (h : chain d t C D) :
    a+5*e + 2^t*a ≤ 2^t*(meet C D+5*e) := by
  induction t generalizing C D with
  | zero =>
    rw [chain] at h
    unfold strong at h
    simp only [pow_zero,one_mul]
    omega
  | succ t ih =>
    rw [chain] at h
    obtain ⟨A,B,hi,E,F,hg⟩ := h
    have h₁ := ih A B hi
    have h₂ := hg.bound
    rw [pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    refine le_trans (b := 2^t*((meet A B+5*e)+a)) ?_
      (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.mul_add,show 2*a = a+a by omega,Nat.mul_add]
    omega

theorem cap (hx : a+5*e ≤ 2^(t+1)*(u+5*e)) :
    a+5*e ≤ 2^t*(min a (2*u+5*e)+5*e) := by
  rcases le_total a (2*u+5*e) with h|h
  · rw [min_eq_left h]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [min_eq_right h,show 2*u+5*e+5*e = 2*(u+5*e) by omega,← Nat.mul_assoc,← pow_succ]
  exact hx

variable [Fintype Ω]

theorem grow (hn : Fintype.card Ω = 2*k+d) (hk : k = 3*a+e) (hd : d = 2*a+e)
    (C D : State Ω k) (hy : meet C D = a+u) (hu : u ≤ a)
    (hx : a+5*e ≤ 2^t*(u+5*e)) : chain d t C D := by
  induction t generalizing C D u with
  | zero =>
    rw [chain]
    unfold strong
    simp only [pow_zero,one_mul] at hx
    omega
  | succ t ih =>
    rw [chain]
    obtain ⟨A,B,h,hs⟩ := backward hn hk hd (min_le_left a (2*u+5*e)) hu
      (min_le_right ..) C D hy
    exact ⟨A,B,ih A B h (min_le_left ..) (cap hx),hs⟩

end FracDenom.Halves
