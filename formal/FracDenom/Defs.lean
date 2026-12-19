/-
Copyright (c) 2026. Formalization of "Superexponential Denominators of
Fractional Chromatic Numbers" (Gray research program, November 2026).

This file contains the *only* definitions a reader must trust in order to
understand the main theorem: fractional colorings and the fractional chromatic
number.  Everything else in the project is proof.
-/
import FracDenom.Prelude

open Finset

namespace FracDenom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fractional coloring of `G`: a nonnegative real weight on each vertex subset,
vanishing off independent sets, such that every vertex is covered with total
weight at least one. -/
structure FracColoring (G : SimpleGraph V) where
  /-- the weight of each vertex subset -/
  w : Finset V → ℝ
  nonneg : ∀ I, 0 ≤ w I
  indep : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → w I = 0
  cover : ∀ v, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I

/-- The total weight of a fractional coloring. -/
def FracColoring.weight {G : SimpleGraph V} (f : FracColoring G) : ℝ :=
  ∑ I, f.w I

/-- The fractional chromatic number: the infimum of the total weights of all
fractional colorings. (It is attained: `exists_optimal` in `Basic.lean`. Its rationality is the
theorem `fracChromaticNumber_eq_div` in `Rational.lean`, with denominator at most `|V|!`.) -/
noncomputable def fracChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf (Set.range (FracColoring.weight (G := G)))

end FracDenom
