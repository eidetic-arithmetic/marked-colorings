/-
Expose a comparison of two counts as one rule. The input and
output lists are otherwise unrestricted at equality.
-/
import FracDenom.PetalTests

namespace FracDenom.Petal
open Balance Excess Halves

variable {Ω : Type} [DecidableEq Ω] {m k a b : ℕ} {X U V : State Ω k}

def link := via (upper 2 1 0) (lower 2 1 2)

theorem link_rule : Sketch link 11 := (high (by decide) rfl).via (low (by decide) rfl)

theorem link_le (h : link.holds false m X U V) : meet X U ≤ meet X V := by
  obtain ⟨Y,⟨_,u,_⟩,⟨_,v,_⟩,_⟩ := h
  change meet X U + meet X Y ≤ 2*m at u
  change 2*m ≤ meet X Y + meet X V at v
  omega

theorem link_fill (h : Hop X a b U V) (ha : m ≤ a ∧ a ≤ 2*m) (e : a+b = 2*m) :
    link.holds true m X U V := by
  obtain ⟨hu,hv,Y,hy,p,q⟩ := h
  exact ⟨Y,⟨p,show meet X U + meet X Y = 2*m by omega,fun _ => by omega⟩,
    ⟨q,show 2*m = meet X Y + meet X V by omega,fun _ => by omega⟩,trivial⟩

def line : Rule :=
  ⟨fun b m A Y Z => cmp b (meet A Y) (meet A Z) ∧
    (b = true → m ≤ meet A Y ∧ meet A Y ≤ 2*m)⟩

theorem line_rule : Sketch line 23 := by
  refine Scheme.edit ?_ (link_rule.via link_rule)
  intro Ω _ _ k m hn hk X U V
  constructor
  · rintro ⟨W,p,q,_⟩
    exact ⟨(link_le p).trans (link_le q),by simp⟩
  rintro ⟨e,h⟩
  have hu := h rfl
  have hb : meet X U + (2*m-meet X U) = 2*m := by omega
  change meet X U = meet X V at e
  obtain ⟨W,p,q⟩ := four hn hk X U V rfl e.symm hu hb
  exact ⟨W,link_fill p hu hb,link_fill q hu hb,trivial⟩

end FracDenom.Petal
