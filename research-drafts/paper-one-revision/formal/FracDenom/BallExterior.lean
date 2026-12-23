/-
The exterior need not be connected. Its edges cost at most
its vertices plus the planar girth allowance.
-/
import FracDenom.BallForest
import FracDenom.RoadEar

open SimpleGraph
namespace FracDenom.Balls
open PlanarEmbed

variable {V : Type} {G : SimpleGraph V} {U W : Set V} {g : ℕ}

theorem subplane (hp : IsPlanar (G.induce W)) (h : U ⊆ W) : IsPlanar (G.induce U) :=
  Roads.plane_of_injection hp (Set.inclusion h) (Set.inclusion_injective h) (fun _ _ e => e)

theorem subgirth (hg : (g:ℕ∞) ≤ G.egirth) (U : Set V) : (g:ℕ∞) ≤ (G.induce U).egirth := by
  let i : G.induce U →g G := ⟨Subtype.val,fun e => e⟩
  apply le_egirth.mpr
  intro v w hw
  have hi : Function.Injective i := Subtype.val_injective
  have hh := hg.trans (hw.map hi).egirth_le_length
  simpa using hh

variable [Fintype V]

theorem plane (hp : IsPlanar G) (hg : (g:ℕ∞) ≤ G.egirth) (hl : 2 < g) :
    G.edgeSet.ncard ≤ Fintype.card V + 2*Fintype.card V/(g-2) := by
  classical
  rw [← Set.fintypeCard_eq_ncard,← edgeFinset_card]
  cases isEmpty_or_nonempty V with
  | inl hn =>
    have he := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_eq_zero,Nat.choose_eq_zero_of_lt (by omega)] at he
    exact he.trans (Nat.zero_le _)
  | inr hn =>
    have he := Sweep.budget hp (Classical.arbitrary V) hg hl
    have hi := Nat.div_le_div_right (c := g-2) (Nat.sub_le (2*Fintype.card V) (g+2))
    exact (Nat.le_succ _).trans (he.trans (Nat.add_le_add_left hi _))

theorem outside_edges (hp : IsPlanar (G.induce U)) (hg : (g:ℕ∞) ≤ G.egirth) (hl : 2 < g) :
    (bulk G U).ncard ≤ U.ncard + 2*Fintype.card V/(g-2) := by
  classical
  have he := plane hp (subgirth hg U) hl
  rw [Set.fintypeCard_eq_ncard] at he
  refine (Set.ncard_image_le (Set.toFinite _)).trans (he.trans (Nat.add_le_add_left ?_ _))
  have hh := U.ncard_le_card
  rw [Nat.card_eq_fintype_card] at hh
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hh)

end FracDenom.Balls
