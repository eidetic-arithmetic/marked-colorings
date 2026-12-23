/-
The sum of all the singleton weights of a power equals its output fold.
-/
import FracDenom.BlocksMany

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U : Type} [DecidableEq U] {L : (U → I) → Finset Ω}

variable [Fintype U] (p : Many t d L)

theorem Many.empty : p.weight ∅ = 0 := by
  have h := p.add (A := ∅) (B := ∅) (by simp)
  simpa using h

theorem Many.whole : p.weight univ = t := by
  simpa [p.empty] using p.compl univ

theorem Many.singletons (A : Finset U) : ∑ u ∈ A, p.weight {u} = p.weight A := by
  induction A using Finset.induction with
  | empty => simp [p.empty]
  | @insert u A hu ih =>
    rw [sum_insert hu,ih,← p.add (A := {u}) (B := A) (by simpa using hu),singleton_union]

theorem Many.total : ∑ u, p.weight {u} = t := (p.singletons _).trans p.whole

end FracDenom.Blocks
