/-
The upper bound, with the same number of spare names on both sides.
-/
import FracDenom.TriplingPlan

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

noncomputable def names (P : Fin n → Finset Ω) (A : V → Test C → Bool → Finset Ω)
    (x : V) : Cell C → Finset Ω
  | .inl T => T.val.biUnion P
  | .inr i => A x i.1 i.2.1 ∪ i.2.2.val.biUnion P

theorem Plan.length (p : Plan G r k P A) (x : V) (l : Cell C) :
    (names P A x l).card = 3*k := by
  rcases l with T|j
  · rw [names,(p.groups.piece _).total,Triples.size T.property]
  rw [names,card_union_of_disjoint (p.index _ _ j.2.2.property),
    (p.groups.piece _).total,Triples.size j.2.2.property,p.size]
  omega

theorem Plan.attach (p : Plan G r k P A) (h : attached r x T i) :
    Disjoint (names P A x (.inr i)) (T.biUnion P) := by
  refine disjoint_union_left.mpr ⟨?_,group_disjoint p.groups h.1⟩
  rcases h.2 with b|⟨rfl,u,g⟩
  · exact p.avoids _ _ b
  rw [u,p.root]
  have m := group_disjoint p.groups (disjoint_singleton_left.mpr g)
  simpa using m

theorem Plan.paired (p : Plan G r k P A) (h : link G x y i.2.1 j.2.1)
    (b : i.1 = j.1) (d : Disjoint i.2.2.val j.2.2.val) :
    Disjoint (names P A x (.inr i)) (names P A y (.inr j)) := by
  rcases i with ⟨w,u,e⟩
  rcases j with ⟨w',v,f⟩
  change w = w' at b
  subst w'
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨p.lines h _,p.index x _ f.property⟩,
     disjoint_union_right.mpr ⟨(p.index y _ e.property).symm,group_disjoint p.groups d⟩⟩

theorem Plan.joined (p : Plan G r k P A) {a b : Cell C} (h : join G r x y a b) :
    Disjoint (names P A x a) (names P A y b) := by
  cases a <;> cases b <;> simp only [join] at h
  · exact group_disjoint p.groups h.2
  · exact (p.attach h.2).symm
  · exact p.attach h.2
  exact p.paired h.1 h.2.1 h.2.2

noncomputable def Plan.fold (p : Plan G r k P A) : Fold (graph C G r) Ω (3*k) where
  colors x := names P A x.1 x.2
  size _ := p.length _ _
  separate _ _ := p.joined

theorem lift (g : 9 ≤ n) (h : HasFold G k (3*k+d)) (r : V) (C : Finset (Fin n)) :
    HasFold (graph C G r) (3*k) (n*k+d) := by
  obtain ⟨P,A,p⟩ := plan g (Fintype.card_fin (n*k+d)) h r C
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨p.fold⟩⟩

end FracDenom.Tripling
