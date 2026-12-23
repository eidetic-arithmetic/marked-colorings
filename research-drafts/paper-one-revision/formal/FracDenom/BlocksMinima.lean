/-
The minima of two coordinates cannot both be attained at their weights.
-/
import FracDenom.BlocksGap

open Finset SimpleGraph
namespace FracDenom.Blocks


variable {I : Type} [Fintype I] {P Q R : I → ℕ} {m a b e x y z t d : ℕ}

theorem mass_ge (hp : ∀ i, a ≤ P i) : Fintype.card I * a ≤ mass P := by
  simpa only [mass,sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => hp i))

theorem at_weight (hp : ∀ i, a ≤ P i)
    (h : ¬ Fintype.card I*a + Fintype.card I ≤ mass P) : ∃ i, P i = a := by
  by_contra! he
  have hu := mass_ge (show ∀ i, a+1 ≤ P i from fun i => by have := hp i; have := he i; omega)
  rw [mul_add,mul_one] at hu
  contradiction

theorem one_high (A : Allowance P Q m z)
    (hc : d+2 < Fintype.card I) (ht : a+b+e+1=t) (he : e+z=t)
    (hs : mass P + mass Q + mass R + m = Fintype.card I*t+d)
    (hp : ∀ i, a ≤ P i) (hq : ∀ i, b ≤ Q i) (hr : ∀ i, e ≤ R i) :
    Fintype.card I*a + Fintype.card I ≤ mass P ∨
    Fintype.card I*b + Fintype.card I ≤ mass Q := by
  by_contra! h
  obtain ⟨i,hi⟩ := at_weight hp h.1.not_ge
  obtain ⟨j,hj⟩ := at_weight hq h.2.not_ge
  have hk := A.cross i j
  have hm := mass_ge hr
  rw [hi,hj,show z=a+b+1 by omega] at hk
  rw [← ht] at hs
  simp only [mul_add,mul_one] at hk hs
  omega

theorem weight_lower (A : Allowance P Q m z) (B : Allowance Q R m x)
    (C : Allowance R P m y) (hc : d+2 < Fintype.card I)
    (ha : a+x=t) (hb : b+y=t) (he : e+z=t)
    (hs : mass P + mass Q + mass R + m = Fintype.card I*t+d) : t ≤ a+b+e := by
  by_contra! h
  obtain ⟨ht,hm⟩ := gap hc h ha hb he hs B.full C.full A.full
  have ht' : b+e+a+1 = t := by omega
  have ht'' : e+a+b+1 = t := by omega
  have hs' : mass Q + mass R + mass P + m = Fintype.card I*t+d := by omega
  have hs'' : mass R + mass P + mass Q + m = Fintype.card I*t+d := by omega
  have hp := pointwise A C hc hm ht hb he hs
  have hq := pointwise B A hc hm ht' he ha hs'
  have hr := pointwise C B hc hm ht'' ha hb hs''
  have h1 := one_high A hc ht he hs hp hq hr
  have h2 := one_high B hc ht' ha hs' hq hr hp
  have h3 := one_high C hc ht'' hb hs'' hr hp hq
  have := mass_ge hp
  have := mass_ge hq
  have := mass_ge hr
  rw [← ht] at hs
  simp only [mul_add,mul_one] at hs
  omega

end FracDenom.Blocks
