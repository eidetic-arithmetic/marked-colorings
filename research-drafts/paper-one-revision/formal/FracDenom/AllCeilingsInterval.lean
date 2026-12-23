/-
An initial interval is independent exactly up to the first wrap of the rounding error and the first descent constraint.
-/
import FracDenom.AllCeilingsOrdinary

open Finset SimpleGraph
namespace FracDenom.AllCeilings

open Rings Swing Interpolation CeilingTests
variable {P d c r n t s h q k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}

theorem initial (hd : 0 < d) (hr : 0 < r) (he : P = c*d+r)
    (hs : 0 < s) (hl : r*s ≤ d) : roundUp P d s = c*s+1 := by
  have hj : P*s = d*(c*s)+r*s := by rw [he]; ring
  apply le_antisymm
  · rw [rounded hd,Nat.mul_succ]
    omega
  apply Nat.succ_le_of_lt
  rw [← not_le,rounded hd]
  have := Nat.mul_pos hr hs
  omega

theorem error (hd : 0 < d) (hr : 0 < r) (he : P = c*d+r)
    (hs : 0 < s) (hl : r*s ≤ d) : residual P d s + r*s = d := by
  have hu := remainder hd P s
  rw [initial hd hr he hs hl,Nat.mul_succ,show P*s = d*(c*s)+r*s by rw [he]; ring] at hu
  omega

theorem interval_iff (u : Ratio P d) (hr : 0 < r) (hm : r ≤ d) (he : P = c*d+r)
    (hl : 0 < L) :
    Universal (roundUp P d) (Icc 1 L) ↔ r*L ≤ d ∧ 3*d < P+r := by
  have h1 := error u.den hr he Nat.one_pos (by simpa)
  rw [mul_one] at h1
  constructor
  · intro hu
    have h2 := ((classify u).mp hu _ (mem_Icc.mpr ⟨le_rfl,hl⟩)).2.2.1
    have hk : roundUp P d 1 = c+1 := by
      simpa using initial u.den hr he Nat.one_pos (by simpa)
    have hh := rate hu hk hl (minimum u).floor
    rw [Nat.mul_succ,show P*L = d*(c*L)+r*L by rw [he]; ring] at hh
    omega
  rintro ⟨ha,hb⟩
  apply (classify u).mpr
  intro t ht
  obtain ⟨ht,htl⟩ := mem_Icc.mp ht
  have hm := (Nat.mul_le_mul_left r htl).trans ha
  have hv := error u.den hr he ht hm
  have := Nat.le_mul_of_pos_left t hr
  have := Nat.le_mul_of_pos_right r ht
  refine ⟨ht,by omega,by omega,?_⟩
  intro i hi hit
  have hh := Nat.mul_lt_mul_of_pos_left hit hr
  have := error u.den hr he hi (hh.le.trans hm)
  omega

theorem unique_full (u : Ratio P d) (hr : 0 < r) (hm : r < d) (he : P = c*d+r)
    (hc : 3 ≤ c) : Universal (roundUp P d) (Icc 1 (d-1)) ↔ r = 1 := by
  rw [interval_iff u hr hm.le he (by omega)]
  have hn := Nat.mul_le_mul_right d hc
  refine ⟨fun ⟨h,_⟩ => ?_,fun e => by rw [e,one_mul]; omega⟩
  by_contra hv
  have := Nat.mul_le_mul_right (d-1) (show 2 ≤ r by omega)
  omega

theorem integral (u : Ratio P 1) :
    Universal (roundUp P 1) E ↔ E ⊆ {1} := by
  rw [classify u]
  refine ⟨fun h t ht => mem_singleton.mpr (le_antisymm (h t ht).2.1 (h t ht).1),?_⟩
  intro h t ht
  rw [mem_singleton.mp (h ht)]
  exact Orbit.last_eligible u

end FracDenom.AllCeilings
