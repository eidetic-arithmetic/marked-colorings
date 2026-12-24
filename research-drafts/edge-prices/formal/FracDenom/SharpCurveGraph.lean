/-
Three distinguished vertices, two copies of a graph and a product on the common neighbors.
-/
import FracDenom.ProductDualReserve
import FracDenom.NeighborhoodJump

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}


abbrev Point (V W : Type) := Neighborhood.Node V (V × W)

def relation (G : SimpleGraph V) (H : SimpleGraph W) : Point V W → Point V W → Prop
  | a, .left _ | .left _, a | b, .right _ | .right _, b => True
  | c, .left _ | .left _, c | c, .right _ | .right _, c => True
  | a, .key _ | .key _, a | b, .key _ | .key _, b | c, .key _ | .key _, c => True
  | .left i, .left j | .left i, .right j | .right i, .left j | .right i, .right j => G.Adj i j
  | .left i, .key v | .right i, .key v => G.Adj i v.1
  | .key v, .left i | .key v, .right i => G.Adj v.1 i
  | .key u, .key v => (product G H).Adj u v
  | _, _ => False

def graph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (Point V W) where
  Adj := relation G H
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [relation,adj_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [relation]

lemma adj (x y) : (graph G H).Adj x y ↔ relation G H x y := Iff.rfl

theorem nonedge (G : SimpleGraph V) (H : SimpleGraph W) : ¬ (graph G H).Adj a b := by
  simp [adj,relation]

theorem common (G : SimpleGraph V) (H : SimpleGraph W) (x : Point V W) :
    (graph G H).Adj a x ∧ (graph G H).Adj b x ↔ ∃ v, x = key v := by
  cases x <;> simp [adj,relation]

theorem order (V W : Type) [Fintype V] [Fintype W] :
    Fintype.card (Point V W) = 3 + 2*Fintype.card V + Fintype.card V * Fintype.card W := by
  rw [Neighborhood.order,Fintype.card_prod]

end FracDenom.SharpCurve
