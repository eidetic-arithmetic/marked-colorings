/-
The two even directions account for the classes with divisors four and eight.
-/
import FracDenom.StepCountAllowed

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Run.four (h : Run d a 2 2 c u m l) (v : Slope d a) (w : Loose d a E) :
    E.card ≤ target d 4 := by
  have he := h.count v w
  have := h.start
  have := h.early
  have := h.endval
  have := h.length
  unfold allowance at he
  norm_num [target,bonus]
  split at he <;> omega

theorem Run.eight (h : Run d a 2 4 c u m l) (v : Slope d a) (w : Loose d a E) :
    E.card ≤ target d 8 := by
  have he := h.count v w
  have := h.start
  have := h.early
  have := h.endval
  have := h.length
  unfold allowance at he
  norm_num [target,bonus]
  split at he <;> split <;> omega

theorem Run.other (h : Run d a 4 2 c u m l) (v : Slope d a) (w : Loose d a E) :
    E.card ≤ target d 8 := by
  have he := h.count v w
  have ha := h.aligned
  have := h.start
  have := h.early
  have := h.endval
  have := h.length
  have := h.up
  have := h.under
  have hu : allowance 4 c u = 0 := by
    unfold allowance
    by_cases hh : u = 3
    · rw [hh] at ha ⊢
      split <;> omega
    split <;> omega
  norm_num [target,bonus]
  split <;> omega

end FracDenom.StepCount
