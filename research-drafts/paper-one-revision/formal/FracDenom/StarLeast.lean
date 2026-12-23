/-
A least meeting with a fixed row consists of a single tag.
Only the moving family needs the exchange property here.
-/
import FracDenom.StarMeet

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

variable [Fintype I]

def contacts (X Y : Row n) : Finset (Tag n) :=
  univ.filter (fun q => q.2 ∈ X q.1 ∧ q.2 ∈ Y q.1)

theorem member : q ∈ contacts X Y ↔ Has q X ∧ Has q Y := by simp [contacts,Has]

theorem fewer (ex : Move x y X Z) (hy : Away y Y)
    (h : Has q X) (g : Has q Y) (e : x q.1 = q.2) :
    (contacts Z Y).card < (contacts X Y).card := by
  apply card_lt_card
  refine ⟨?_,fun hs => ?_⟩
  · intro r hr
    obtain ⟨u,v⟩ := member.mp hr
    exact member.mpr ⟨(removing ex hy u v).1,v⟩
  obtain ⟨hu,hv⟩ := member.mp (hs (member.mpr ⟨h,g⟩))
  exact (removing ex hy hu hv).2 e.symm

theorem least (m : Room n k) (c : Cross k F G) (s : Stable k F)
    (hx : ∃ X, Valid k X ∧ F X) (v : Valid k Y) (g : G Y) :
    ∃ X q, Valid k X ∧ F X ∧ Single q X Y := by
  classical
  let P (d : ℕ) := ∃ X, Valid k X ∧ F X ∧ (contacts X Y).card = d
  obtain ⟨Z,hZ,hf⟩ := hx
  have hp : ∃ d, P d := ⟨_,Z,hZ,hf,rfl⟩
  obtain ⟨X,u,f,he⟩ := Nat.find_spec hp
  obtain ⟨q,h₁,h₂⟩ := c u v f g
  refine ⟨X,q,u,f,h₁,h₂,fun r h₃ h₄ => ?_⟩
  by_contra hn
  obtain ⟨a,b,ha,hb,ea,eb,hab⟩ := pair m u h₃ h₁ hn
  obtain ⟨x,hx,hy,_⟩ := spare m u v a
  obtain ⟨y,hy₁,hy₂,hyx⟩ := spare m u v x
  obtain ⟨A,e⟩ := move ha hx
  obtain ⟨B,w⟩ := move hb hy₁
  rcases s u f e w hab hyx.flip with hu|hv
  · exact Nat.find_min hp ((fewer e hy h₃ h₄ ea).trans_eq he) ⟨A,valid e u,hu,rfl⟩
  exact Nat.find_min hp ((fewer w hy₂ h₁ h₂ eb).trans_eq he) ⟨B,valid w u,hv,rfl⟩

end FracDenom.Stars
