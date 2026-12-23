/-
Use at most m-a places on the auxiliary side when the input
has count at least m+a. The other side carries the remainder.
-/
import FracDenom.CeilHalf

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m a n u w : ℕ}
    {X Y W : State Ω k} {P : Rule}

def takeAway (P : Rule) :=
  node (upper 2 1 0) (node (replaceInput P) idle inside.swap.turn).turn idle

theorem away_rule (p : Sketch P n) : Sketch (takeAway P) (n+18) :=
  ((high (by decide) rfl).node
    (((replace_rule p).node blank inside_rule.swap.turn).turn) blank).grow (by omega)

theorem away_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : (takeAway P).holds false m X Y W) (f : m+a ≤ meet X Y) :
    ∃ V U, m+a ≤ meet X V ∧ P.holds false m X V U ∧ meet X U+a ≤ meet X W+m := by
  obtain ⟨R,⟨_,e,_⟩,⟨U,⟨V,⟨_,g,_⟩,s,_⟩,_,b⟩,_⟩ := h
  have l := inside_le hn hk b X
  change meet X Y + meet X R ≤ 2*m at e
  change 2*m ≤ meet X R + meet X V at g
  exact ⟨V,U,by omega,s,by omega⟩

theorem away_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ha : a ≤ m) (hy : meet X Y = m+a)
    (h₁ : m ≤ m-a+w ∧ m-a+w ≤ 3*m) (h₂ : u ≤ m-a+w ∧ m-a+w ≤ u+2*m)
    (p : ∀ U, meet X U = u → P.holds true m X Y U) :
    ∃ W, meet X W = w ∧ (takeAway P).holds true m X Y W := by
  obtain ⟨R,d,r⟩ := neighbor hn hk X Y (v := m-a) (by omega) (by omega)
  obtain ⟨W,g,e⟩ := neighbor hn hk X R (v := w) (by omega) (by omega)
  obtain ⟨U,f,t⟩ := inside_choose (X := X) (u := u) hn hk g (by omega) (by omega) (by omega)
  exact ⟨W,e,R,⟨d,show meet X Y + meet X R = 2*m by omega,fun _ => by omega⟩,
    ⟨U,⟨Y,⟨sym _ _ d,show 2*m = meet X R + meet X Y by omega,fun _ => by omega⟩,
      p _ f,trivial⟩,trivial,t⟩,trivial⟩

end FracDenom.Rounded
