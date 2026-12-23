/-
Least possible first tight fold with or without allowing tight tests in an independent initial interval.
-/
import FracDenom.IntegerLineAtoms

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}
open Swing Interpolation
variable {q h d L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {T : AddSubmonoid ℕ}

def minimumFold (c L : ℕ) := if c = 3 then L+2 else L/2+1

theorem minimum_iff (hd : 0 < d) (hc : 3 ≤ c) (hl : 2 ≤ L) :
    (∃ f, FirstTight c f d ∧ Universal f (Icc 1 L)) ↔ minimumFold c L ≤ d := by
  rw [range_iff hd hc,minimumFold]
  split <;> omega

def minimumLoose (c L : ℕ) := if c = 3 then L+2 else L+1

theorem loose_iff (hd : 0 < d) (hc : 3 ≤ c) (hl : 0 < L) :
    (L < d ∧ ∃ f, FirstTight c f d ∧ Universal f (Icc 1 L)) ↔ minimumLoose c L ≤ d := by
  rw [range_iff hd hc,minimumLoose]
  split <;> omega

theorem multiples_iff (hd : 0 < d) (hc : 3 ≤ c) (hl : 0 < L) :
    (L < d ∧ Universal (Atoms.base c (Atoms.multiples d)) (Icc 1 L)) ↔ minimumLoose c L ≤ d := by
  by_cases e : L < d
  · rw [periodic hd hc e,minimumLoose]
    split <;> omega
  rw [minimumLoose]
  split <;> omega

end FracDenom.IntegerLine
