/- The common vertex-cost function of the base-three count compiler.
   Kept separate so program combinators need not import the graph proofs. -/
import FracDenom.Count

namespace FracDenom.Base3

/-- The number of vertices of the graph of a count program. -/
def cost {V : Type} [Fintype V] (P : Count.Prog V) : ℕ :=
  12 + 6 * Fintype.card V + 6 * P.eqs.length + 39 * P.adds.length + 3 * P.fulls.length +
    3 * P.zeros.length

end FracDenom.Base3
