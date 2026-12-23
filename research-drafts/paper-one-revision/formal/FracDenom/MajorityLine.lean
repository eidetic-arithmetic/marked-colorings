/-
Repetitions on two perpendicular lines force a common center.
-/
import FracDenom.MajoritySupport

open Finset SimpleGraph
namespace FracDenom.Majority

variable {I : Type} {A : I → I → I → Prop} {x y z u v w : I}

def Repeat (A : I → I → I → Prop) (x y : I) : Prop :=
  ∃ i j, i ≠ j ∧ A x y i ∧ A x y j

theorem Free.cross (p : Free A) (h : Repeat A x y) (g : A u v w) :
    x = u ∨ y = v := by
  obtain ⟨i,j,hn,hi,hj⟩ := h
  by_contra! he
  exact hn ((((p.meet hi g).resolve_left he.1).resolve_left he.2).trans
    (((p.meet hj g).resolve_left he.1).resolve_left he.2).symm)

theorem Free.single (p : Free A) (h : Repeat A x y) (g : Repeat A u v) :
    x = u ∧ y = v := by
  obtain ⟨i,_,_,hi,_⟩ := id g
  by_cases hx : x = u
  · subst u
    obtain ⟨s,t,r,hc,hs⟩ := p.first x
    exact ⟨rfl,((p.cross h hc).resolve_left hs).trans
      ((p.cross g hc).resolve_left hs).symm⟩
  have he := (p.cross h hi).resolve_left hx
  subst v
  obtain ⟨s,t,r,hc,ht⟩ := p.second y
  exact ⟨((p.cross h hc).resolve_right ht).trans
    ((p.cross g hc).resolve_right ht).symm,rfl⟩

theorem Free.perp (p : Free A) (h : Repeat A x y) (g : Repeat (turn A) v z) : y = v := by
  obtain ⟨i,j,hn,hi,hj⟩ := g
  by_contra e
  exact hn (((p.cross h hi).resolve_right e).symm.trans ((p.cross h hj).resolve_right e))

theorem Free.around (p : Free A) (h : Repeat A x y) (g : Repeat (turn (turn A)) z x) :
    Around A x y z := by
  obtain ⟨i,j,k,hb,hi⟩ := p.first x
  have h₁ := (p.cross h hb).resolve_left hi
  have h₂ : z = k := (p.rot.rot.cross g (show turn (turn A) k i j from hb)).resolve_right hi
  subst j k
  intro l m n a
  have h₃ := p.cross h a
  have h₄ : z = n ∨ x = l := p.rot.rot.cross g (show turn (turn A) n l m from a)
  have h₅ := p.meet hb a
  unfold Near
  by_cases he : x = l
  · have : i ≠ l := he ▸ hi.symm
    tauto
  tauto

end FracDenom.Majority
