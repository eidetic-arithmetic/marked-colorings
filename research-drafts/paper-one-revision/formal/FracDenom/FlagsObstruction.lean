/-
Symmetric choice converts compatible graph colors to an impossible odd labeling.
-/
import FracDenom.FlagsTokens

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}
variable {V : Type} {D : ℕ} {C : V → Fin (m+1)} {P : Finset Letter → Bool → V → Prop}

theorem bar_nonempty (hx : X.Nonempty) : (bar X).Nonempty := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨flip x,by simpa using hx⟩

theorem Test.impossible (h : Test m D C P) : False := by
  classical
  have hu (X : Finset Letter) : ∃ x, Face (m+2*D) X → X.Nonempty → Token D C P X x := by
    by_cases he : Face (m+2*D) X ∧ X.Nonempty
    · obtain ⟨x,hx⟩ := h.token he.1 he.2
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨(0,false),fun hx hv => (he ⟨hx,hv⟩).elim⟩
  choose l hl using hu
  let L (X) := if Encodable.encode X < Encodable.encode (bar X) then l X else flip (l (bar X))
  have he (X) (hx : Face (m+2*D) X) (hh : X.Nonempty) : Token D C P X (L X) := by
    unfold L
    split
    · exact hl X hx hh
    simpa only [bar_bar] using (hl _ hx.reverse (bar_nonempty hh)).reverse h
  have hs : Odd (m+2*D) (m+2*D-1) L := by
    refine ⟨fun X hx hh => (he X hx hh).bound h,?_,?_⟩
    · intro X hx hh
      have hn : Encodable.encode X ≠ Encodable.encode (bar X) :=
        fun e => hx.different hh (Encodable.encode_injective e)
      unfold L
      rw [bar_bar]
      rcases lt_or_gt_of_ne hn with hr|hr <;> simp [hr,hr.not_gt]
    intro X Y hx hy hg
    exact (he X hx (hy.mono hg)).distinct h hx hg (he Y (hx.subset hg) hy)
  have := hs.tucker
  have := h.pos
  omega

end FracDenom.Flags
