/-
The bag-and-walk formulation of the planar degree reduction agrees
with the tree decomposition used by the determinant calculation.
-/
import FracDenom.Strip
import FracDenom.PlanarDeg4Embed

open SimpleGraph
namespace FracDenom

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

theorem TreewidthLE.spread :
    TreewidthLE G t ↔ Nonempty (PlanarDeg4Embed.TreeDecomp G t) := by
  constructor
  · classical
    rintro ⟨I,i,d,h⟩
    exact ⟨⟨I,d.tree,d.isTree,d.bag,h,d.vertex,d.edge,
      fun v _ _ hx hy => walk_in (d.connected v) hx hy⟩⟩
  · rintro ⟨d⟩
    refine ⟨d.I,inferInstance,⟨d.T,d.isTree,d.bag,d.cover_vert,d.cover_edge,?_⟩,d.bag_card⟩
    rintro v ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨w,h⟩ := d.connected v i j hi hj
    exact ⟨w.induce {i | v ∈ d.bag i} h⟩

end FracDenom

namespace FracDenom
open Finset

/-- A pair of rows of finite tiles. No assumptions on internal edges. -/
theorem two_rows {n m : ℕ} (hn : 0 < n) (q : Fin n × Bool → ℕ) (h : ∀ c, q c ≤ m)
    (G : SimpleGraph (Σ c, Fin (q c)))
    (ha : ∀ ⦃x y⦄, G.Adj x y → x.1.1.val ≤ y.1.1.val+1) :
    TreewidthLE G (2*(2*m)-1) := by
  let c : (Σ c, Fin (q c)) → Bool × Fin m := fun x =>
    (x.1.2,⟨x.2.val,x.2.isLt.trans_le (h x.1)⟩)
  refine Strip.width ⟨fun x => x.1.1.val,fun x => x.1.1.isLt,?_,ha⟩ hn
  intro j
  have hc : Fintype.card (Bool × Fin m) = 2*m := by simp
  rw [← hc]
  apply Strip.fibers _ c _ j
  rintro ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩ he he'
  have h₁ : a = a' := Fin.ext he
  have h₂ : b = b' := congrArg Prod.fst he'
  subst a' b'
  have h₃ : x = y := Fin.ext (congrArg (fun t : Bool × Fin m => t.2.val) he')
  rw [h₃]

end FracDenom
