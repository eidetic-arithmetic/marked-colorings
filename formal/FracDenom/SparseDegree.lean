/- The sparse and dense polytope bounds with maximum degree four. -/
import FracDenom.SectorDegree
import FracDenom.SparsePolytope

open Finset
namespace FracDenom.Base3
open _root_.FracDenom.Count Lin

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

theorem polytope3_sparse4 (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (A₀ : Finset W) (B : Fin m → Finset W),
      Exact A c G A₀ B ∧ DegLE G 4 ∧ A₀.card = 2 ∧
      (∀ i, (B i).card = 2 ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      Fintype.card W ≤ 33 * (12 + 6 * m + 20151 *
        ∑ r, (supportSize A r + 1) * rowLength A c r) := by
  classical
  obtain ⟨W,i1,i2,G,A₀,B,h,hd,ha,hb,hN⟩ := exact_of_prog4 hne hbox (sparseProg A c)
    Sum.inl (fun u hu r => by simpa [Poly.val] using sparseProg_sound A c hu r)
    (fun s _ z hz hA => sparseProg_complete A c z hz hA)
  exact ⟨W,i1,i2,G,A₀,B,h,hd,ha,hb,hN.trans (Nat.mul_le_mul_left _ (sparseProg_cost A c))⟩

theorem polytope3_linear4 (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (A₀ : Finset W) (B : Fin m → Finset W),
      Exact A c G A₀ B ∧ DegLE G 4 ∧ A₀.card = 2 ∧
      (∀ i, (B i).card = 2 ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      Fintype.card W ≤ 33 * (33 * (m + 1) + 6717 * (Fintype.card R * (m + 1) * (bitLen A c + 2))) := by
  classical
  obtain ⟨W,i1,i2,G,A₀,B,h,hd,ha,hb,hN⟩ := exact_of_prog4 hne hbox (sparseProg A c)
    Sum.inl (fun u hu r => by simpa [Poly.val] using sparseProg_sound A c hu r)
    (fun s _ z hz hA => sparseProg_complete A c z hz hA)
  exact ⟨W,i1,i2,G,A₀,B,h,hd,ha,hb,hN.trans (Nat.mul_le_mul_left _ (sparseProg_cost_dense A c))⟩

end FracDenom.Base3
