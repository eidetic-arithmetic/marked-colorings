/-
Three circular prices with sum of slopes eight. Two of them
test opposite sides of the same multiple. Their excess can
reach two for the first time at any chosen fold.
-/
import FracDenom.CriticalBills

namespace FracDenom.Eleven
open Swing Rings

variable {p u s t : ℕ}

def triple (p u s : ℕ) :=
  roundUp (2*p+u) p s + roundUp (3*p+2-u) p s + roundUp (3*p-2) p s

theorem triple_price (hp : 2 < p) (hu : 2 < u) (hv : u ≤ p+1) : Price (triple p u) :=
  ((Price.round (by omega : 0 < p) (by omega : 2*p < 2*p+u)).add
    (Price.round (by omega : 0 < p) (by omega : 2*p < 3*p+2-u))).add
    (Price.round (by omega : 0 < p) (by omega : 2*p < 3*p-2))

theorem below (hp : 0 < p) (a s : ℕ) : p*roundUp a p s < a*s+p := by
  exact (Nat.mul_div_le (a*s+(p-1)) p).trans_lt (by omega)

theorem triple_max (hp : 2 < p) (hv : u ≤ p+1) (s : ℕ) :
    triple p u s ≤ 8*s + 2*off p s := by
  have hk : 0 < p := by omega
  have he : 2*p+u+(3*p+2-u)+(3*p-2) = 8*p := by omega
  by_cases h : p ∣ s
  · obtain ⟨a,rfl⟩ := h
    rw [triple,rounded_mul hk,rounded_mul hk,rounded_mul hk,← add_mul,← add_mul,he]
    simp [off,mul_assoc]
  have hh := Nat.add_lt_add (Nat.add_lt_add (below hk (2*p+u) s)
    (below hk (3*p+2-u) s)) (below hk (3*p-2) s)
  have hl : p*triple p u s < p*(8*s+3) := by
    unfold triple
    rw [mul_add,mul_add p]
    apply hh.trans_eq
    rw [show p*(8*s+3) = (8*p)*s+p+p+p by ring,← he]
    ring
  have := lt_of_mul_lt_mul_left hl hk.le
  rw [off,ite_eq_right h]
  omega

theorem triple_value (hp : 2 < p) (hu : 2 < u) (hv : u ≤ p+1)
    (hs : 0 < s) (ht : 2*s < p) (hw : u*s < p+2*s) :
    triple p u s = 8*s + if p < u*s then 2 else 1 := by
  have hk : 0 < p := by omega
  have hl := Nat.mul_lt_mul_of_pos_right hu hs
  have ha : roundUp (3*p+2-u) p s = 3*s := by
    have hx := Nat.mul_le_mul_right s (show u ≤ 3*p+2 by omega)
    rw [add_mul,show 3*p*s = p*(3*s) by ring] at hx
    apply ceil_eq hk <;> rw [Nat.sub_mul,add_mul,show 3*p*s = p*(3*s) by ring] <;> omega
  have hb : roundUp (3*p-2) p s = 3*s := by
    have hx := Nat.mul_le_mul_right s (show 2 ≤ 3*p by omega)
    rw [show 3*p*s = p*(3*s) by ring] at hx
    apply ceil_eq hk <;> rw [Nat.sub_mul,show 3*p*s = p*(3*s) by ring] <;> omega
  rw [triple,ha,hb]
  split
  · have hc : roundUp (2*p+u) p s = 2*s+2 := by
      apply ceil_eq hk <;> rw [add_mul,show 2*p*s = p*(2*s) by ring,mul_add,mul_two] <;> omega
    omega
  have hc : roundUp (2*p+u) p s = 2*s+1 := by
    apply ceil_eq hk <;> rw [add_mul,show 2*p*s = p*(2*s) by ring,mul_add,mul_one] <;> omega
  omega

end FracDenom.Eleven
