/-
Two-name descent in the three-fold interval. A linear expression avoids truncated prices.
-/
import FracDenom.TriplingExtract

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}
variable {w : Test C} {i j : Row C}
variable {A : V → Test C → Bool → Finset Ω}
variable {B : Fold (graph C G r) Ω t}

def cost (n k t : ℕ) := (n - 6)*k + 2*t

def Slot (k t : ℕ) := 0 < t ∧ t ≤ 3*k ∧ 3*k ≤ t+2

theorem wide (c : C.card = 9) : 9 ≤ n := by
  have h := card_le_univ C
  rwa [c,Fintype.card_fin] at h

theorem Slot.pos (a : Slot k t) : 0 < k := by unfold Slot at a; omega

theorem Slot.bottom (a : Slot k t) : 3*k - 2 ≤ t ∧ 3*k - 2 + 2 = 3*k := by
  unfold Slot at a; omega

theorem Slot.form (a : Slot k t) (g : 9 ≤ n) :
    cost n k t + 2*(3*k-t) = n*k := by
  have := a.2.1
  have := Nat.mul_le_mul_right k (by omega : 6 ≤ n)
  unfold cost; rw [Nat.sub_mul]; omega

theorem Slot.scale (a : Slot k t) (g : 9 ≤ n) :
    3 * cost n k t = n*t + (n-6)*(3*k-t) := by
  rw [cost,Nat.mul_sub,Nat.sub_mul n 6 t]
  have m := Nat.mul_le_mul_left (n-6) a.2.1
  have l := Nat.mul_le_mul_right t (show 6 ≤ n by omega)
  rw [Nat.sub_mul n 6 t] at m
  rw [mul_left_comm (n-6) 3 k] at m ⊢
  omega

theorem full (g : 9 ≤ n) : cost n k (3*k) = n*k := by
  rw [cost,Nat.sub_mul]
  have := Nat.mul_le_mul_right k (show 6 ≤ n by omega)
  omega

theorem first (g : 9 ≤ n) (s : 0 < k) : cost n k (3*k-2) + 4 = n*k := by
  have := full (k:=k) g
  unfold cost at *
  omega

theorem slide {b : ℕ} (s : t ≤ m) (h : HasFold G m (b+2*m)) :
    HasFold G t (b+2*t) := by
  induction m,s using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    apply ih
    apply Descent.lower (by omega)
    rwa [show b+2*m+2 = b+2*(m+1) by omega]

theorem low (c : C.card = 9) (a : Slot k t) (h : HasFold (graph C G r) t m) :
    cost n k t ≤ m := by
  have g := wide c
  have j := a.pos
  have l := Nat.mul_le_mul_right k (show 1 ≤ n-6 by omega)
  by_contra! v
  unfold cost at v
  have p := h.pad (show m ≤ (n-6)*k-1+2*t by omega)
  have b := bottom_lower c a.bottom.2 (first g j) (slide a.bottom.1 p)
  unfold cost at b
  omega

end FracDenom.Tripling
