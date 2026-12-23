/-
If the weights were too small, the gap would be one and fewer than c names could be unassigned.
-/
import FracDenom.BlocksCross

open Finset SimpleGraph
namespace FracDenom.Blocks


variable {I : Type} [Fintype I] {P Q R : I → ℕ} {m a b e x y z t d : ℕ}

theorem gap {c P Q R : ℕ}
    (hc : d+2 < c) (ht : a+b+e < t)
    (ha : a+x=t) (hb : b+y=t) (he : e+z=t)
    (hs : P+Q+R+m = c*t+d)
    (h1 : c*(c*x) ≤ c*Q+c*R+m) (h2 : c*(c*y) ≤ c*R+c*P+m)
    (h3 : c*(c*z) ≤ c*P+c*Q+m) :
    a+b+e+1 = t ∧ m < c := by
  have hv := Nat.mul_le_mul_right m (show 3 ≤ c by omega)
  have hd := Nat.mul_lt_mul_of_pos_left (show d < c by omega) (show 0 < c by omega)
  have hs' := congrArg (c * ·) hs
  simp only [mul_add] at hs'
  constructor
  · by_contra h
    have hk := Nat.mul_le_mul_left c (Nat.mul_le_mul_left c
      (show t+t+(1+1) ≤ x+y+z by omega))
    simp only [mul_add,mul_one] at hk
    omega
  by_contra! h
  have hm := Nat.mul_le_mul_left c h
  have hk := Nat.mul_le_mul_left c (Nat.mul_le_mul_left c
    (show t+t+1 ≤ x+y+z by omega))
  simp only [mul_add,mul_one] at hk
  omega

theorem minimum_line {c p P Q R : ℕ}
    (hc : d+2 < c) (hm : m < c) (ht : a+b+e+1=t)
    (hb : b+y=t) (he : e+z=t) (hs : P+Q+R+m = c*t+d)
    (hl : c*p ≤ P) (h₁ : c*z ≤ c*p+Q+m) (h₂ : c*y ≤ c*p+R+m) :
    a ≤ p := by
  by_contra! h
  have hu := Nat.mul_le_mul_left c (show p+1 ≤ a by omega)
  have hh := congrArg (c * ·) (show y+z = t+a+1 by omega)
  simp only [mul_add,mul_one] at hu hh
  omega

theorem pointwise
    (A : Allowance P Q m z) (B : Allowance R P m y)
    (hc : d+2 < Fintype.card I) (hm : m < Fintype.card I) (ht : a+b+e+1=t)
    (hb : b+y=t) (he : e+z=t)
    (hs : mass P + mass Q + mass R + m = Fintype.card I*t+d) (i : I) : a ≤ P i := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ P univ_nonempty
  have hl : Fintype.card I*P j ≤ mass P := by
    simpa only [sum_const,card_univ,smul_eq_mul,mass] using sum_le_sum hj
  exact (minimum_line hc hm ht hb he hs hl (A.bound j) (B.transpose.bound j)).trans
    (hj i (mem_univ i))

end FracDenom.Blocks
