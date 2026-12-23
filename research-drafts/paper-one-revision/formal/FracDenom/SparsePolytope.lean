/-
The sparse count program gives the same graph over the reals and at every
integral scale. All graph construction remains in Base3.exact_of_prog;
a bounded-degree version of that interface applies without changing this
arithmetic proof.
-/
import FracDenom.Base3
import FracDenom.SparseProgram

open Finset

namespace FracDenom.Base3

open _root_.FracDenom.Count

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The sparse arithmetic compiler feeds the existing graph compiler. The
exact vertex count is exposed once for both sparse and dense corollaries. -/
theorem exact_of_sparseProg (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (A₀ : Finset W) (B : Fin m → Finset W),
      Exact A c G A₀ B ∧ Fintype.card W = cost (sparseProg A c) := by
  classical
  exact exact_of_prog hne hbox (sparseProg A c)
    Sum.inl (fun u hu r => by simpa [Poly.val] using sparseProg_sound A c hu r)
    (fun s _ z hz hA => sparseProg_complete A c z hz hA)

/-- Exact polytope representation of size linear in sparse row data. -/
theorem polytope3_sparse (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (A₀ : Finset W) (B : Fin m → Finset W),
      Exact A c G A₀ B ∧ Fintype.card W ≤ 12 + 6 * m + 20151 *
        ∑ r, (supportSize A r + 1) * rowLength A c r := by
  classical
  obtain ⟨W, i1, i2, G, A₀, B, h, hcard⟩ := exact_of_sparseProg A c hne hbox
  exact ⟨W, i1, i2, G, A₀, B, h, hcard ▸ sparseProg_cost A c⟩

end FracDenom.Base3
