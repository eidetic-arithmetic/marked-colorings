/-
Upper bounds for the number of free names and for each sum of residual plane counts.
-/
import FracDenom.MajorityCover

open Finset SimpleGraph
namespace FracDenom.Majority


variable {c P Q R m h u : ℕ}

theorem number (hc : 3 ≤ c) (hs : P+Q+R+m+2 = c*h+c)
    (hv : c*(c*(c*h)) ≤ c*(c*P)+c*(c*Q)+c*(c*R)+u)
    (ht : u + m*2 ≤ m*(c+c+c)) : m ≤ c+1 := by
  by_contra! he
  have hx : c+2 ≤ m := he
  have ha := Nat.mul_le_mul_left (c*c) hs.le
  have hq : (c*c+2)*(c+2) + (3*c)*m ≤ (c*c+2)*m + (3*c)*(c+2) := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hx
    rw [hj,hi]
    ring_nf
    omega
  have hsquare : 4*c < c*c+4 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hc
    rw [hi]
    ring_nf
    omega
  ring_nf at ha hv ht hq hsquare
  omega

theorem plane (hc : 3 ≤ c) (hs : P+Q+R+m+2 = c*h+c)
    (hv : c*(c*h) ≤ c*(c*0)+c*Q+c*R+u)
    (ht : u + m*2 ≤ m*(1+c+c)) (hm : m ≤ c+1) : P+2 < 2*c := by
  by_contra! he
  have hb := Nat.mul_le_mul_left c he
  have hh := Nat.mul_le_mul_left c hs.le
  have hf : c*m+(c+1) ≤ c*(c+1)+m := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hc
    have hn := Nat.mul_le_mul_left (2+i) hm
    rw [hi] at hn ⊢
    ring_nf at hn ⊢
    omega
  ring_nf at hb hh hf hv ht
  omega

end FracDenom.Majority
