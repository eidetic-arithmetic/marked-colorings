/-
Three consecutive prices per input fold. The zero fee specifies the drop set.
-/
import FracDenom.TriplingTransfer
import FracDenom.DoublingPeriodic

open Finset SimpleGraph
namespace FracDenom.Tripling


open Base3 Higher Levels
open Doubling (fee StrictAt allowance)
open scoped Classical
variable {n k m t d q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {C : Finset (Fin n)} {r : V} {P : ℕ → Prop} {f : ℕ → ℕ}

def Tripled (n : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) :=
  ∀ ⦃k t⦄, Slot k t → f t = cost n k t + fee P k

def limitDegree (n : ℕ) := factor n * (degreeCap 3+1) - 1

def coefficient (n : ℕ) := factor n * allowance 3

theorem slot (h : 0 < t) : Slot ((t+2)/3) t := by unfold Slot; omega

theorem top (h : 0 < k) : Slot k (3*k) := ⟨by omega,le_rfl,by omega⟩

theorem Tripled.top (p : Tripled n P f) (g : 9 ≤ n) (h : 0 < k) :
    f (3*k) = n*k + fee P k := by
  rw [p (Tripling.top h),full g]

theorem Tripled.zero (p : Tripled n P f) (g : 9 ≤ n) (h : 0 < k) :
    f (3*k) = n*k ↔ P k := by
  rw [p.top g h]; simp [fee]

theorem Tripled.tight (p : Tripled n P f) (g : 9 ≤ n) (h : 0 < t) :
    3*f t = n*t ↔ ∃ i, 0 < i ∧ P i ∧ t = 3*i := by
  constructor
  · intro a
    have b := slot h
    let i := (t+2)/3
    have u : 3*i-t = 0 := by
      have d := Nat.mul_le_mul_right (3*i-t) (show 1 ≤ n-6 by omega)
      change Slot i t at b
      rw [p b,mul_add,b.scale g] at a
      omega
    have l : t = 3*i := by have := b.2.1; unfold i at *; omega
    refine ⟨i,b.pos,(p.zero g b.pos).mp ?_,l⟩
    rw [l,mul_left_comm n 3] at a
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) a
  rintro ⟨i,u,v,rfl⟩
  rw [(p.zero g u).mpr v,mul_left_comm]

theorem Setup.law [Fintype V] [DecidablePred P] (p : Setup C G r)
    (a : ∀ i, 0 < i → LeastFold G i (if P i then 3*i else 3*i+1)) :
    Tripled n P (foldPrice (graph C G r)) := by
  intro k t j
  have h := a k j.pos
  have w : HasFold G k (3*k+1) := h.1.pad (by split <;> omega)
  rw [p.prices j w,← foldPrice.le,h.eq,fee]
  split_ifs <;> omega

end FracDenom.Tripling
