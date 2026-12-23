/-
Two balls centered on one plane have at least two points in common.
-/
import FracDenom.MajorityBound

open Finset SimpleGraph
namespace FracDenom.Majority

variable {I : Type} {A : I → I → I → Prop} {x y z u v w : I}
variable [DecidableEq I] {X Y Z : Finset I} {a b c : I}

theorem overlap (ha : a ∈ X) (hb : b ∈ Y) (hc : c ∈ Z) (hu : u ∈ X) (hv : v ∈ Y)
    (hx : 2 ≤ X.card) :
    2 ≤ (cone X Y Z a b c ∩ cone X Y Z u v c).card := by
  by_cases he : a = u ∧ b = v
  · obtain ⟨rfl,rfl⟩ := he
    rw [inter_self]
    have := cone_card (X := X) (a := a) hb hc
    have := card_pos.mpr (show Y.Nonempty from ⟨b,hb⟩)
    have := card_pos.mpr (show Z.Nonempty from ⟨c,hc⟩)
    omega
  apply one_lt_card.mpr
  refine ⟨(a,v,c),mem_inter.mpr ⟨cone_point ha hv hc (.inr (.inr ⟨rfl,rfl⟩)),
    cone_point ha hv hc (.inr (.inl ⟨rfl,rfl⟩))⟩,
    (u,b,c),mem_inter.mpr ⟨cone_point hu hb hc (.inr (.inl ⟨rfl,rfl⟩)),
    cone_point hu hb hc (.inr (.inr ⟨rfl,rfl⟩))⟩,?_⟩
  intro e
  exact he ⟨congrArg Prod.fst e,(congrArg (fun t => t.2.1) e).symm⟩

end FracDenom.Majority
