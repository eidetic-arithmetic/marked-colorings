/-
Three specific loose folds, at a fractional price between
two and five halves.
-/
import FracDenom.CeilingValues

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

theorem example_three :
    Exact 2 3 172 71 {26,7,2} ∧ roundUp 172 71 2 = 5 ∧
      roundUp 172 71 7 = 17 ∧ roundUp 172 71 26 = 63 := by
  have c : Chain 2 3 172 71 63 26 {26,7,2} :=
    (begin_chain (by decide : 0 < 2)).step.step
  have a := c.pair.large
  refine ⟨⟨a,c.lower,c.bound,c.size,c.start,?_,
    (Low.criterion ..).mpr ⟨three a,Price.circle a,c.tests⟩,independent a c.tests⟩,
    by decide,by decide,by decide⟩
  intro s hs
  have := c.range s hs
  omega

end FracDenom.CeilingTests
