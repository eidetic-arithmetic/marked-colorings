/-
Duplicating a vertex of the check circle at an input vertex of degree
at most two lets us realize every desired order modulo 3p.
-/
import FracDenom.CircleMonoid
import FracDenom.Twins

open SimpleGraph
namespace FracDenom.Rings
variable {V : Type} {p k m : ℕ} [NeZero p] {F : SimpleGraph V}
    {x y : Vertex V p}

lemma Link.check_local (he : Link p k F x y) (h : x.2.1 = 2 ∨ y.2.1 = 2) :
    x.1 = y.1 := by
  cases he <;> first | rfl | simp at h

lemma check_local (a : (graph p k F).Adj x y) (h : x.2.1 = 2) : x.1 = y.1 := by
  rcases (SimpleGraph.fromRel_adj ..).mp a with ⟨-,e|e⟩
  · exact e.check_local (Or.inl h)
  · exact (e.check_local (Or.inr h)).symm

variable [Fintype V] [DecidableEq V] (h : Ratio p k)
    {A : ℕ → Prop} [DecidablePred A]
include h

theorem padded (hc : Curve p k A (graph p k F)) (v : V)
    (hv : (F.neighborSet v).ncard ≤ 2) (hm : m < 3*p) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      Fintype.card W = 3*p*Fintype.card V+m ∧ Curve p k A H := by
  let a : Vertex V p := (v,2,0)
  let H := Twins.graph (graph p k F) a m
  have ht := Twins.retract (graph p k F) a m
  have ha := Link.adj (F := F) (Link.inside v 2
    (jump h (0 : ZMod p) le_rfl (by have := h.room; omega)))
  refine ⟨_,inferInstance,inferInstance,H,by rw [Fintype.card_sum,order,Fintype.card_fin],
    Twins.connected hc.connected ha m,Twins.degree hc.degree ?_,
    ht.chi.trans hc.chi,fun s => (ht.price s).trans (hc.at_order s)⟩
  intro y e
  have hy : v = y.1 := check_local e rfl
  have := degree_at (F := F) y k (D := 2) (hy ▸ hv)
  omega

end FracDenom.Rings
