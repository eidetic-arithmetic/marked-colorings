/-
Only a square of depth two or a three by three by three box can pass the volume test.
-/
import FracDenom.MajorityZero

open Finset SimpleGraph
namespace FracDenom.Majority


variable {x y z c m n : ℕ}

theorem boxes (hz : 2 ≤ z) (hy : z ≤ y) (hx : y ≤ x) (he : n+2 = y+z) :
    n * (x+n) ≤ x*y*z+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
  rcases hz.eq_or_lt with he'|hg
  · have : n = y := by omega
    rw [this,← he']
    ring_nf
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ z from hg)
  have : n = 3+i+j+(1+i) := by omega
  rw [this]
  ring_nf
  omega

theorem ordered_limit (hc : 3 ≤ c) (hz : 2 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hcx : x ≤ c) (hm : m+c+2 ≤ x+y+z) (hv : x*(y*z)+m*2 ≤ m*(x+y+z)) :
    8 ≤ x+y+z ∧ z < m ∧ m*(x+y+z) ≤ x*(y*z)+m*2+1 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ y+z from by omega)
  have he : n+2=y+z := by omega
  have hb := boxes hz hy hx he
  have ht : x*y*z ≤ m*(x+n) := by
    rw [show x+y+z=x+n+2 by omega,mul_add] at hv
    rw [mul_assoc]
    omega
  have hm' : m = n := by
    by_contra h
    have hi := Nat.mul_le_mul_right (x+n) (show m+1 ≤ n by omega)
    rw [add_mul,one_mul] at hi
    omega
  subst m
  have hlarge : 3 ≤ y := by
    by_contra! hl
    rw [show y=2 by omega,show z=2 by omega,show n=2 by omega] at ht
    omega
  rw [← mul_assoc x y z]
  refine ⟨by omega,by omega,?_⟩
  rw [show x+y+z=x+n+2 by omega,mul_add]
  omega

theorem limit (hc : 3 ≤ c) (hz : 2 ≤ z) (hy : z ≤ y) (hx : z ≤ x)
    (hcx : x ≤ c) (hcy : y ≤ c) (hm : m+c+2 ≤ x+y+z) (hv : x*(y*z)+m*2 ≤ m*(x+y+z)) :
    8 ≤ x+y+z ∧ z < m ∧ m*(x+y+z) ≤ x*(y*z)+m*2+1 := by
  rcases le_total y x with h|h
  · exact ordered_limit hc hz hy h hcx hm hv
  rw [add_comm x y,mul_left_comm x y] at hv ⊢
  exact ordered_limit hc hz hx h hcy (by omega) hv

end FracDenom.Majority
