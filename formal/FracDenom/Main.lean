/-
Hadamard's upper bound `sd(N) ≤ N^{N/2}` (`upper_bound_half`).  The lower bound, with explicit
constants and degree at most `17`, is in `OneEdge.lean`.
-/
import FracDenom.Map
import FracDenom.Rational

open Finset

namespace FracDenom

/-- **Hadamard's upper bound**: some denominator `q` of `χ_f` satisfies `q² ≤ N^N`, so
`log sd(N) ≤ (1/2) N log N`. -/
theorem upper_bound_half {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ q ^ 2 ≤ Fintype.card V ^ Fintype.card V ∧
      fracChromaticNumber G = p / q := by
  obtain ⟨p, q, hq, -, hqs, h⟩ := fracChromaticNumber_eq_div' G
  exact ⟨p, q, hq, hqs, h⟩

end FracDenom
