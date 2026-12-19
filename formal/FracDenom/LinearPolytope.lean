/- Dense estimate as a corollary of the sparse count compiler. -/
import FracDenom.SparsePolytope

open Finset

namespace FracDenom.Base3

open _root_.FracDenom.Count Lin
variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- **Polytopes at base three, linear size.**  Every nonempty rational polytope
`{x : A x ≤ c}` in the unit cube is represented exactly, over the reals and at every integral
scale, by a graph with `χ_f = 3` of size linear in the dense description
(marks of one vertex, no degree bound). -/
theorem polytope3_linear (A : R → Fin m → ℤ) (c : R → ℤ) (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (A₀ : Finset W)
      (B : Fin m → Finset W), Exact A c G A₀ B ∧
        Fintype.card W ≤ 33 * (m + 1) + 6717 * (Fintype.card R * (m + 1) * (bitLen A c + 2)) := by
  classical
  obtain ⟨W, i1, i2, G, A₀, B, h, hcard⟩ := exact_of_sparseProg A c hne hbox
  exact ⟨W, i1, i2, G, A₀, B, h, hcard ▸ sparseProg_cost_dense A c⟩

end FracDenom.Base3
