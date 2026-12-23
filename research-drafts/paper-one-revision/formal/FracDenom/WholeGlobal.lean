/-
At a common minimum at most one position in the entire product falls short.
-/
import FracDenom.WholeDiagonal

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
variable (p : Color I t κ m L) (q : Packing κ m g v)
include p q

theorem sole (s : Bottom (cube L v) t f) (h : g x = g y) (l : g a = g b)
    (r : one (cube L v) x f < one (cube L v) y f)
    (w : one (cube L v) a f < one (cube L v) b f) : x = a := by
  by_cases n : g a = g x
  · rcases le_total (one (cube L v) b f) (one (cube L v) y f) with e|e
    · exact unique_low p q h (n.trans h) r (w.trans_le e)
    exact unique_low p q (n.symm.trans l) l (r.trans_le e) w
  have d : x ≠ y := fun k => r.ne (by rw [k])
  have e : a ≠ b := fun k => w.ne (by rw [k])
  have j : x ≠ a := fun k => n (by rw [k])
  have i : y ≠ b := fun k => n (by rw [h,k,l])
  have m := merged_gap p q h d l e n f
  rw [s.free (system p q),s.free (system p q),sum_pair i,sum_pair j] at m
  omega

end FracDenom.Whole
