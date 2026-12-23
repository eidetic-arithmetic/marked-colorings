/-
An upper bound in terms of the length and the error drop of a single short step.
-/
import FracDenom.StepCountCount

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def estimate (d r j : ℕ) := (d-1)/(r*j) + (r-2)/2 + (j-1)

theorem Run.bound_count (h : Run d a r j c u m l) (v : Slope d a) (w : Loose d a E) :
    E.card ≤ estimate d r j := by
  refine (h.count v w).trans ?_
  have hm : m ≤ (d-1)/(r*j) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (h.up.trans h.under) h.drop)]
    have hh := h.length
    rw [mul_add r,mul_left_comm r m] at hh
    have := Nat.mul_pos h.drop h.start
    omega
  have hu := h.early
  have hl := h.endval
  unfold estimate allowance
  split <;> omega

theorem long_bound (v : Slope d a) (w : Loose d a E) (h : Direction d a r j c)
    (hs : r*j < d) : E.card ≤ estimate d r j := by
  obtain ⟨u,m,l,hv⟩ := h.run hs
  exact hv.bound_count v w

theorem estimate_le (hB : 0 < B) (hz : B < r*j)
    (h : ((r-2)/2 + (j-1)) * B * (r*j) ≤ d*(r*j-B)) : estimate d r j ≤ d/B := by
  rw [Nat.le_div_iff_mul_le hB]
  let k := (d-1)/(r*j)
  have ht : k*(r*j) ≤ d := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have he : d*(r*j-B)+d*B = d*(r*j) := by rw [← mul_add,Nat.sub_add_cancel hz.le]
  apply le_of_mul_le_mul_right _ (hB.trans hz)
  change ((k+(r-2)/2+(j-1))*B)*(r*j) ≤ _
  rw [add_assoc,add_mul,add_mul,mul_right_comm k B]
  exact (add_le_add (Nat.mul_le_mul_right _ ht) h).trans_eq ((add_comm ..).trans he)

end FracDenom.StepCount
