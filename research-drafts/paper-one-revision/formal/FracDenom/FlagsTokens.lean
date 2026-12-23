/-
Short signed faces are labeled by their length. Long faces can use any compatible graph color.
-/
import FracDenom.FlagsTop

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}
variable {V : Type} {D : ℕ} {C : V → Fin (m+1)} {P : Finset Letter → Bool → V → Prop}

structure Test (m D : ℕ) (C : V → Fin (m+1)) (P : Finset Letter → Bool → V → Prop) : Prop where
  pos : 1 ≤ D
  offer : ∀ ⦃X b k p⦄, Face (m+2*D) X → Run X b k p → 2*D ≤ k+1 → ∃ v, P X b v
  reverse : ∀ ⦃X b v⦄, P X b v → P (bar X) (!b) v
  different : ∀ ⦃X Y b v w⦄, Face (m+2*D) X → Y ⊆ X → P X b v → P Y (!b) w → C v ≠ C w

def Token (D : ℕ) (C : V → Fin (m+1)) (P : Finset Letter → Bool → V → Prop)
    (X : Finset Letter) (x : Letter) :=
  ∃ k p, Top X x.2 k p ∧
    ((k+1 < 2*D ∧ x.1+1 = k) ∨ (2*D ≤ k+1 ∧ ∃ v, P X x.2 v ∧ x.1 = 2*D-2+(C v).val))

theorem Test.token (h : Test m D C P) (hx : Face (m+2*D) X) (he : X.Nonempty) :
    ∃ x, Token D C P X x := by
  obtain ⟨b,k,p,hp⟩ := hx.top he
  by_cases ht : k+1 < 2*D
  · exact ⟨(k-1,b),k,p,hp,Or.inl ⟨ht,Nat.sub_add_cancel hp.pos⟩⟩
  obtain ⟨v,hv⟩ := h.offer hx hp.toRun (by omega)
  exact ⟨(2*D-2+(C v).val,b),k,p,hp,Or.inr ⟨by omega,v,hv,rfl⟩⟩

theorem Token.reverse (h : Token D C P X x) (t : Test m D C P) : Token D C P (bar X) (flip x) := by
  obtain ⟨k,p,hp,he⟩ := h
  refine ⟨k,p,hp.reverse,?_⟩
  rcases he with hu|⟨hu,v,hv,hc⟩
  · exact Or.inl hu
  exact Or.inr ⟨hu,v,t.reverse hv,hc⟩

theorem Token.bound (h : Token D C P X x) (t : Test m D C P) : x.1 < m+2*D-1 := by
  obtain ⟨k,p,hp,he⟩ := h
  have := t.pos
  rcases he with hu|⟨hu,v,-,hv⟩
  · omega
  have := (C v).isLt
  omega

theorem Token.distinct (h : Token D C P X x) (t : Test m D C P) (hx : Face (m+2*D) X)
    (hy : Y ⊆ X) (g : Token D C P Y y) : y ≠ flip x := by
  rintro rfl
  obtain ⟨k,p,hp,he⟩ := h
  obtain ⟨l,q,hq,hg⟩ := g
  simp only [flip] at hq hg
  rcases he with ⟨hu,hu'⟩|⟨hu,v,hv,hv'⟩ <;> rcases hg with ⟨hw,hw'⟩|⟨hw,w,hw',hf⟩
  · have hl : l = k := by omega
    rw [hl] at hq
    have := hp.start hx (hq.toRun.grow hy)
    simp at this
  · omega
  · omega
  exact t.different hx hy hv hw' (Fin.ext (by omega))

end FracDenom.Flags
