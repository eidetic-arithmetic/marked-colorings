/-
Integer estimates for the number of residual names and row stars.
-/
import FracDenom.EdgeGridCover

open Finset
namespace FracDenom.EdgeGrid

variable {c P R m h d k L N z w : ℕ}

theorem free_budget (hc : 3 ≤ c) (e : P+R+m+2 = c*h+c)
    (a : c*(c*(2*c-1)*h) ≤ c*((2*c-1)*P) + c*(2*c-1)*R + m*(5*c-4)) :
    m ≤ c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show 2*(3+k)-1 = 5+2*k by omega,show 5*(3+k)-4 = 11+5*k by omega] at a
  by_contra! b
  have l : 4+k ≤ m := by omega
  have h1 := congrArg (fun v => (3+k)*(5+2*k)*v) e
  have h2 := Nat.mul_le_mul_left (4+6*k+2*k*k) l
  linarith only [a,h1,h2,Nat.zero_le k,Nat.zero_le (k*k)]

theorem row_budget (hc : 3 ≤ c) (e : P+R+m+2 = c*h+c) (q : m ≤ c)
    (a : c*(2*c-1)*h ≤ (2*c-1)*P + m*(4*c-3)) :
    R ≤ 2*c-3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show 2*(3+k)-1 = 5+2*k by omega,show 4*(3+k)-3 = 9+4*k by omega] at a
  by_contra! b
  have l : 4+2*k ≤ R := by omega
  have h1 := congrArg (fun v => (5+2*k)*v) e
  have h2 := Nat.mul_le_mul_left (5+2*k) l
  have h3 := Nat.mul_le_mul_left (4+2*k) q
  linarith only [a,h1,h2,h3,Nat.zero_le k]

theorem star_budget (hc : 3 ≤ c) (e : P+R+m+2 = c*h+c)
    (a : c*((2*c-1)*h) ≤ c*P + (2*c-1)*R + m*(4*c-3)) :
    c*h+2 ≤ c+R+3*m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show 2*(3+k)-1 = 5+2*k by omega,show 4*(3+k)-3 = 9+4*k by omega] at a
  by_contra! b
  have l : 2+k+R+3*m ≤ (3+k)*h := by omega
  have h1 := congrArg (fun v => (3+k)*v) e
  have h2 := Nat.mul_le_mul_left (2+k) l
  linarith only [a,h1,h2,Nat.zero_le k,Nat.zero_le (k*k)]

end FracDenom.EdgeGrid
