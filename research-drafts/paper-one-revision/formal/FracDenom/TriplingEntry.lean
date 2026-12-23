/-
A selected entry cannot take more than two groups less two names from the six-letter palette.
-/
import FracDenom.TriplingCenter

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}
variable {w : Test C} {i j : Row C}
variable {A : V → Test C → Bool → Finset Ω}
variable {B : Fold (graph C G r) Ω t}

noncomputable def entry (B : Fold (graph C G r) Ω t) (w : Test C) (x : V)
    (u : Bool) (e : Finset (Fin n)) :=
  if h : e ∈ pairs (univ \ w.val) then B.colors (x,.inr ⟨w,u,⟨e,h⟩⟩) else ∅

theorem at_entry (B : Fold (graph C G r) Ω t) (w : Test C) (x : V) (u : Bool)
    (h : e ∈ pairs (univ \ w.val)) :
    entry B w x u e = B.colors (x,.inr ⟨w,u,⟨e,h⟩⟩) := dite_eq_left h

noncomputable def view (B : Fold (graph C G r) Ω t) (w : Test C) (D : Finset Ω)
    (x : V) (u : Bool) (e : Finset (Fin n)) := entry B w x u e \ D

variable [Fintype Ω]

theorem Ready.route (p : Ready B k U J D P w) : Route U J := (p.home r).route

theorem Ready.index (p : Ready B k U J D P w) (j : e ∈ J) :
    e ∈ pairs (univ \ w.val) :=
  pair_mono (fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp p.free i⟩) (p.route.sub j)

theorem Ready.attach (p : Ready B k U J D P w) (j : e ∈ J) (l : T ∈ tri univ)
    (d : Disjoint e T) (a : Disjoint w.val T ∨ (x = r ∧ u = false ∧ key w ∉ T)) :
    Disjoint (entry B w x u e) (center B x T) := by
  rw [at_entry _ _ _ _ (p.index j),at_center _ _ l]
  exact B.separate ⟨rfl,d,a⟩

theorem Ready.enough (p : Ready B k U J D P w) (x : V) (u : Bool) (j : e ∈ J) :
    k ≤ (view B w D x u e).card := by
  apply (p.home x).force j
  · rw [at_entry _ _ _ _ (p.index j),B.size,p.fold]
  intro T t d
  exact p.attach j ((p.home x).on t) d (.inl (Disjoint.mono_right (down t) p.free))

theorem Ready.separate (p : Ready B k U J D P w) (l : link G x y u v)
    (a : e ∈ J) (b : f ∈ J) (d : Disjoint e f) :
    Disjoint (view B w D x u e) (view B w D y v f) := by
  apply Disjoint.mono sdiff_subset sdiff_subset
  rw [at_entry _ _ _ _ (p.index a),at_entry _ _ _ _ (p.index b)]
  exact B.separate ⟨l,rfl,d⟩

end FracDenom.Tripling
