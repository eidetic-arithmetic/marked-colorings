/-
Geometric hypotheses at an exposed pair and on a piece to attach there.
-/
import FracDenom.AmplifierPaths
import FracDenom.AmplifierRanks
import FracDenom.SeamDegree
import FracDenom.SeamPlane
import FracDenom.Fold

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
open PlanarEmbed Theta
variable {w D : ℕ}

structure Frame [Fintype V] (G : SimpleGraph V) (a b : V) (w D : ℕ) : Prop where
  ne : a ≠ b
  missing : ¬ G.Adj a b
  order : 3 ≤ Fintype.card V
  triangle : ∃ v, TriangleAt G v
  survives : Survives G
  degree : DegLE G D
  first : (G.neighborSet a).ncard ≤ 2
  second : (G.neighborSet b).ncard ≤ 2
  plane : IsPlanar (G ⊔ edge a b)
  width : TreewidthLE (G ⊔ edge a b) w
  path : Last G a b (w+1)

structure Block (H : SimpleGraph (Face n)) (x y : Face n) (w D : ℕ) : Prop where
  more : 0 < n
  ne : x ≠ y
  missing : ¬ H.Adj x y
  fresh : x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1
  survives : Survives (H ⊔ edge 0 1)
  degree : DegLE H D
  first : 2 + (H.neighborSet 0).ncard ≤ D
  second : 2 + (H.neighborSet 1).ncard ≤ D
  firstOut : (H.neighborSet x).ncard ≤ 2
  secondOut : (H.neighborSet y).ncard ≤ 2
  plane : ∃ g z, IsStraightLineEmbedding (H ⊔ edge x y) g ∧ Span g z
  width : ∀ {V : Type} {G : SimpleGraph V} {a b : V} (e : a ≠ b),
    TreewidthLE (G ⊔ edge a b) w → TreewidthLE (graph G e (H ⊔ edge x y)) w
  path : Segment H x y (w+1)

variable [Fintype V]

theorem Frame.insert (h : Frame G a b w D) (z : Block H x y w D) :
    Frame (graph G h.ne H) (link h.ne n x) (link h.ne n y) w D := by
  obtain ⟨hx,hx',hy,hy'⟩ := z.fresh
  refine ⟨(link h.ne n).injective.ne z.ne,fun g => z.missing (at_new g hx hx'),
    h.order.trans ?_,?_,Seam.survives h.survives h.order h.ne z.survives z.more,
    limit h.ne h.degree z.degree ((Nat.add_le_add_right h.first _).trans z.first)
      ((Nat.add_le_add_right h.second _).trans z.second),
    (fresh_degree _ _ _ hx hx').trans z.firstOut,
    (fresh_degree _ _ _ hy hy').trans z.secondOut,?_,?_,h.path.insert h.ne z.path⟩
  · rw [Fintype.card_sum]; exact Nat.le_add_right ..
  · obtain ⟨v,u,t,hu,ht,he⟩ := h.triangle
    exact ⟨.inl v,.inl u,.inl t,from_left _ _ hu,from_left _ _ ht,from_left _ _ he⟩
  · obtain ⟨_,_,hg,hs⟩ := z.plane
    rw [← plus_edge _ _ _ z.ne]
    exact Seam.plane h.plane h.ne h.missing hg hs
  · rw [← plus_edge _ _ _ z.ne]
    exact z.width _ h.width

theorem Frame.close (h : Frame G a b w D) (hD : 3 ≤ D) :
    TwoConnected G ∧ TwoConnected (G ⊔ edge a b) ∧ DegLE (G ⊔ edge a b) D := by
  refine ⟨h.survives.full h.order,(survive_mono h.survives le_sup_left).full h.order,?_⟩
  intro v
  by_cases e : v = a ∨ v = b
  · classical
    let r := if v = a then b else a
    have hs : (G ⊔ edge a b).neighborSet v ⊆ Insert.insert r (G.neighborSet v) := by
      intro t g
      rcases g with g|g
      · exact Or.inr g
      left
      rw [edge_adj] at g
      unfold r
      split <;> grind
    have hz : (G.neighborSet v).ncard ≤ 2 := e.elim (fun p => p.symm ▸ h.first)
      (fun p => p.symm ▸ h.second)
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le ..).trans
      ((Nat.succ_le_succ hz).trans hD))
  refine (Set.ncard_le_ncard ?_).trans (h.degree v)
  rintro t (g|g)
  · exact g
  exact (e (((edge_adj ..).mp g).1.imp And.left And.left)).elim

end FracDenom.Amplifier
