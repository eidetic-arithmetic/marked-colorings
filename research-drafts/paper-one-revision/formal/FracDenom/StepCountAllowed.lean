/-
For a prime divisor in the table the prefix is determined by the first residue.
-/
import FracDenom.StepCountCuts

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem prime_allowance (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7)
    (hc : 0 < c) (hl : c < r) (hu : 0 < u) (he : u < r) (ha : r ∣ c*u+1) :
    allowance r c u ≤ bonus u r := by
  have h : u ≤ 6 := by omega
  unfold allowance bonus
  interval_cases u <;> rcases hr with rfl|rfl|rfl|rfl <;> first | omega | (split_ifs <;> omega)

theorem Run.prime (h : Run d a r 1 c u m l) (v : Slope d a) (w : Loose d a E)
    (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7) : E.card ≤ target d r := by
  have ht : l = 0 := by have := h.endval; omega
  have hu := h.early
  have he := h.length
  rw [one_mul,mul_one,ht,add_zero] at he
  have hv := prime_allowance hr h.up h.under h.start hu h.aligned
  have hh : target d r = m+bonus u r := by
    unfold target bonus
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num <;> first | omega | (split_ifs <;> omega)
  rw [hh]
  have := h.count v w
  omega

end FracDenom.StepCount
