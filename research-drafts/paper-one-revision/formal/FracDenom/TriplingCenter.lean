/-
At the lower budget all central copies admit one choice of the six letters and the outside groups.
-/
import FracDenom.TriplingLift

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

noncomputable def center (B : Fold (graph C G r) Ω t) (x : V)
    (T : Finset (Fin n)) : Finset Ω :=
  if h : T ∈ tri univ then B.colors (x,.inl ⟨T,h⟩) else ∅

theorem at_center (B : Fold (graph C G r) Ω t) (x : V) (i : T ∈ tri univ) :
    center B x T = B.colors (x,.inl ⟨T,i⟩) := dite_eq_left i

theorem across (B : Fold (graph C G r) Ω t) (h : x = y ∨ G.Adj x y) :
    Across univ (center B x) (center B y) := by
  intro E i F j s
  rw [at_center _ _ i,at_center _ _ j]
  exact B.separate ⟨h,s⟩

structure Budget (C : Finset (Fin n)) (Ω : Type) [Fintype Ω] (t k : ℕ) : Prop where
  nine : C.card = 9
  fold : t + 2 = 3*k
  names : Fintype.card Ω + 4 = n*k

variable [Fintype Ω]

theorem Budget.wide (p : Budget C Ω t k) : 9 ≤ n := by
  have := card_le_univ C
  rwa [p.nine,Fintype.card_fin] at this

theorem Budget.central (p : Budget C Ω t k) (B : Fold (graph C G r) Ω t) (x : V) :
    Data univ k (center B x) := by
  refine ⟨⟨?_,across B (.inl rfl)⟩,by rw [card_univ,Fintype.card_fin]; exact p.wide,
    by rw [card_univ,Fintype.card_fin]; exact p.names⟩
  intro T h
  rw [at_center _ _ h,B.size,p.fold]

theorem Budget.through (p : Budget C Ω t k)
    (a : Anchor univ k (center B x) U J D P) (h : G.Connected) :
    ∀ y, Anchor univ k (center B y) U J D P := by
  suffices b : ∀ u v, G.Walk u v → Anchor univ k (center B u) U J D P →
      Anchor univ k (center B v) U J D P from fun y => b _ _ (h x y).some a
  intro u v q
  induction q with
  | nil => exact id
  | cons d _ ih => exact fun a' => ih (a'.relay (p.central B _) (across B (.inr d)))

structure Ready (B : Fold (graph C G r) Ω t) (k : ℕ) (U : Finset (Fin n))
    (J : Finset (Finset (Fin n))) (D : Finset Ω) (P : Fin n → Finset Ω)
    (w : Test C) [Fintype Ω] : Prop extends Budget C Ω t k where
  home : ∀ x, Anchor univ k (center B x) U J D P
  free : Disjoint w.val U

theorem Budget.ready (p : Budget C Ω t k) (B : Fold (graph C G r) Ω t) (h : G.Connected) :
    ∃ U J D P w, Ready B k U J D P w := by
  obtain ⟨U,J,D,P,a⟩ := (p.central B r).anchor
  have i := card_le_card (show C ∩ U ⊆ U from inter_subset_right)
  have := card_sdiff_add_card_inter C U
  have := p.nine
  have := a.route.six
  obtain ⟨Z,l,z⟩ := exists_subset_card_eq (by omega : 3 ≤ (C \ U).card)
  let w : Test C := ⟨Z,mem_powersetCard.mpr ⟨l.trans sdiff_subset,z⟩⟩
  exact ⟨_,_,_,_,w,p,p.through a h,Disjoint.mono_left l sdiff_disjoint⟩

end FracDenom.Tripling
