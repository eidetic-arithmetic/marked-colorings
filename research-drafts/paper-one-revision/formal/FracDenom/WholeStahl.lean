/-
The predicted price is exact after truncation at c times the next fold minus one.
-/
import FracDenom.WholePrices

open Finset SimpleGraph
namespace FracDenom.Whole


open IntegerLine Palettes
variable {c s t n b q r : ℕ} {V : Type} {G : SimpleGraph V}
variable {H : Finset (ℕ × ℕ)} [Nonempty H]

theorem residue_bound (e : t+r=s*q) (h : r<s) {k : ℕ} (l : t ≤ s*k) : q ≤ k := by
  by_contra! w
  have a := Nat.mul_le_mul_left s (Nat.succ_le_of_lt w)
  rw [Nat.mul_succ] at a
  omega

theorem below (hs : 0 < s) (hc : 3 ≤ c) (e : t+r=s*q) (h : r<s) (d : ℕ)
    (hb : b ≤ c-2) (w : HasFold (Farey.kg (c*s+d) s hs) t (c*t+b)) :
    (c-2)*r+d*q ≤ b := by
  rcases (read_price hs hc hb d).mp w with ⟨k,l,m⟩|⟨l,m,k,z⟩
  · have u := residue_bound e h l.ge
    have := Nat.mul_le_mul_left s u
    rw [show r=0 by omega,mul_zero,zero_add]
    exact (Nat.mul_le_mul_left d u).trans m
  have u := residue_bound e h (k:=k) (by omega)
  have := Nat.mul_le_mul_left s u
  rw [m,zero_mul,add_zero,l]
  simpa using Nat.mul_le_mul_left (c-2) (show r ≤ 1 by omega)

theorem arithmetic (hc : 3 ≤ c) (e : t+r=s*q) (d : ℕ) :
    q*(c*s+d)-2*r = c*t+((c-2)*r+d*q) := by
  have u := congrArg (c * ·) e
  rw [mul_add,← mul_assoc] at u
  have v := Nat.mul_le_mul_right r (by omega : 2 ≤ c)
  rw [mul_comm q,add_mul,Nat.sub_mul]
  omega

theorem truncated (hs : 0 < s) (hc : 3 ≤ c) (e : t+r=s*q) (h : r<s) (d : ℕ) :
    min (foldPrice (Farey.kg (c*s+d) s hs) t) (c*t+(c-1)) =
      min (q*(c*s+d)-2*r) (c*t+(c-1)) := by
  rw [arithmetic hc e d]
  have a := upper hs hc d e
  have u := floor hs c d t
  set b := foldPrice (Farey.kg (c*s+d) s hs) t - c*t
  by_cases l : b ≤ c-2
  · have w := below hs hc e h d l (foldPrice.le.mp (by omega))
    omega
  omega

theorem price (hs : 0 < s) (hc : 3 ≤ c) (e : t+r=s*q) (h : r<s) (d : ℕ)
    (l : (c-2)*r+d*q ≤ c-1) :
    foldPrice (Farey.kg (c*s+d) s hs) t = q*(c*s+d)-2*r := by
  have a := upper hs hc d e
  have w := truncated hs hc e h d
  rw [arithmetic hc e d] at w ⊢
  omega

theorem three (hs : 0 < s) (e : t+r=s*q) (h : r<s) (l : r ≤ 2) :
    foldPrice (Farey.kg (3*s) s hs) t = q*(3*s)-2*r := by
  simpa using price hs (c:=3) le_rfl e h 0 (by simpa using l)

end FracDenom.Whole
