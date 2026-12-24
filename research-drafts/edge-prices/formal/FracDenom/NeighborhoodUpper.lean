/-
A feasible vector of demands colors the template on the original named lists.
-/
import FracDenom.NeighborhoodOutside

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable [DecidableEq Ω] {A B C R : Finset Ω} {X Y : I → Finset Ω}
variable {D : Finset Ω} {P : I → Finset Ω} {L : W → Finset Ω}

variable [Fintype I] [Fintype Ω]

theorem sufficient (k : Proper K ρ) (ha : #A = s) (hb : #B = s)
    (v : Budget K ρ s #(A \ B) (Fintype.card Ω)) :
    PairSets (graph K ρ) a b s A B := by
  obtain ⟨t,m,h,g,l⟩ := v
  obtain ⟨C,X,Y,hc,u⟩ := choose_inside ha hb rfl h
  obtain ⟨p,P,L,w⟩ := distribute ha hb rfl h g l
  let J : Node I W → Finset Ω := inner A B C X Y
  let D := outer ρ P L
  have hd (x y : Node I W) : Disjoint (D x) (J y) :=
    sdiff_disjoint.mono (outside_data w x) (inside_data u y)
  refine ⟨⟨fun x => J x ∪ D x,?_,?_⟩,union_empty _,union_empty _⟩
  · intro x
    rw [card_union_of_disjoint (hd x x).symm]
    cases x with
    | a => exact (add_zero _).trans ha
    | b => exact (add_zero _).trans hb
    | c => exact (add_zero _).trans hc
    | left i =>
      change #(X i) + #(P i) = s
      rw [u.left.count,w.base.count,Nat.add_sub_of_le (p i)]
    | right i =>
      change #(Y i) + #(P i) = s
      rw [u.right.count,w.base.count,Nat.add_sub_of_le (p i)]
    | key v =>
      change #(∅ : Finset Ω) + #(P (ρ v) ∪ L v) = s
      rw [card_empty,zero_add,card_union_of_disjoint (w.avoid _ _),w.base.count,w.count,
        Nat.sub_add_cancel (p _)]
  intro x y e
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨inside_edges u e,(hd y x).symm⟩,
      disjoint_union_right.mpr ⟨hd x y,outside_edges w k e⟩⟩

end FracDenom.Neighborhood
