/-
Connectedness makes the central coloring rule common to all vertices.
-/
import FracDenom.DoublingGraph

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}
variable {hc : 3 ≤ c} {B : Fold (graph hc G) Ω (2*k+1)} {z : Tri c}

noncomputable def lists (B : Fold (graph hc G) Ω (2*k+1)) (x : V) (u : Option (Tri c))
    (e : Finset (Letters c)) :=
  if d : e.card = 2 then B.colors (x,u,⟨e,d⟩) else ∅

theorem at_pair (B : Fold (graph hc G) Ω (2*k+1)) (x : V) (u : Option (Tri c))
    (e : Finset (Letters c)) (d : e.card = 2) : lists B x u e = B.colors (x,u,⟨e,d⟩) :=
  dite_eq_left d

theorem coloring (B : Fold (graph hc G) Ω (2*k+1)) (x : V) (u : Option (Tri c)) :
    Coloring k (lists B x u) where
  size e d := by rw [at_pair _ _ _ _ d,B.size]
  apart := by
    intro e f h j a
    rw [at_pair _ _ _ _ h,at_pair _ _ _ _ j]
    exact B.separate (.inl ⟨rfl,a,.inl rfl⟩)

variable [Fintype Ω]

theorem Rule.next (q : Rule k Z l) (w : G.Adj x y) (g : Follows Z l (lists B x none)) :
    Follows Z l (lists B y none) := by
  intro e h o ho
  rw [at_pair _ _ _ _ h] at ho
  refine q.cross hc (coloring B x none) g h ?_
  intro f d n
  rw [at_pair _ _ _ _ d]
  exact disjoint_left.mp (B.separate (.inr ⟨w.symm,.inl ⟨rfl,rfl,n⟩⟩)) ho

theorem Rule.all (q : Rule k Z l) (u : G.Connected) (g : Follows Z l (lists B x none)) :
    ∀ y, Follows Z l (lists B y none) := by
  suffices a : ∀ r s, G.Walk r s → Follows Z l (lists B r none) → Follows Z l (lists B s none) by
    exact fun y => a _ _ (u.preconnected x y).some g
  intro r s w
  induction w with
  | nil => exact id
  | cons d _ ih => exact fun g' => ih (q.next d g')

omit [Fintype Ω] in
theorem attached (B : Fold (graph hc G) Ω (2*k+1)) (x : V) (z : Tri c)
    (e : Finset (Letters c)) (u : e ∈ pairs z.val) (f : Finset (Letters c))
    (v : f.card = 2) (n : Disjoint e f) :
    Disjoint (lists B x (some z) e) (lists B x none f) := by
  obtain ⟨h,j⟩ := mem_powersetCard.mp u
  rw [at_pair _ _ _ _ j,at_pair _ _ _ _ v]
  exact B.separate (.inl ⟨rfl,n,.inr (.inl ⟨z,rfl,h,rfl⟩)⟩)

end FracDenom.Doubling
