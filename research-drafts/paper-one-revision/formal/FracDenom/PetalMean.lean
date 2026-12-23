/-
One recursive triangle, two new central vertices, four pair
tests, and two auxiliary lists give the inequality. Four more
steps remove any constraint on the names of the output list.
-/
import FracDenom.PetalLine

namespace FracDenom.Petal
open Balance Excess Halves

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m x y z n : ℕ}
    {D A U Z : State Ω k} {P : Rule}

def cell (P : Rule) := node
  (node P.swap
     (side₁₃ (.low 1) (side₂₃ (.high 1) (fan (.low 2) .edge .edge)))
     (require (.high 1) idle))
  (fan .edge .edge .edge) (require (.low 2) idle)

def mean (P : Rule) := via (cell P) line

theorem cell_rule (p : Sketch P n) : Sketch (cell P) (n+14) :=
  Scheme.node
    (Scheme.node p.swap
      (((scheme_fan (by decide) (by decide) (by decide)).second (by decide)).first (by decide))
      (blank.side (by decide)))
    (scheme_fan (by decide) (by decide) (by decide)) (blank.side (by decide))

theorem mean_rule (p : Sketch P n) : Sketch (mean P) (n+38) := (cell_rule p).via line_rule

theorem mean_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : (mean P).holds false m D A Z) :
    ∃ U, P.holds false m A D U ∧ meet A D + meet A U ≤ 2*meet D Z := by
  obtain ⟨W,⟨V,⟨U,p,⟨du,vu,F,fd,fv,fu⟩,av,_⟩,⟨E,ed,ew,ev⟩,aw,_⟩,hs,_⟩ := h
  have g : Sum m A D U V W E F := by
    refine ⟨?_,?_,?_,aw,fd,fu,fv,ed,ev,ew⟩
    · simpa using (show 1*m ≤ meet D U from du)
    · simpa [meet_comm V U] using (show meet V U ≤ 1*m from vu)
    · simpa using (show meet A V ≤ 1*m from av)
  exact ⟨U,p,(g.bound hn hk).trans (Nat.mul_le_mul_left 2 hs.1)⟩

theorem mean_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hz : m ≤ z ∧ z ≤ 2*m) (hx : z ≤ x ∧ x ≤ z+m)
    (he : x+y = 2*z) (had : meet A D = x) (hdz : meet D Z = z)
    (fill : ∀ U, meet A U = y → P.holds true m A D U) :
    (mean P).holds true m D A Z := by
  obtain ⟨U,V,W,E,F,h,au,dw,du,uv,av,aw,fd⟩ := add_fill hn hk hz hx he A D had
  refine ⟨W,⟨V,⟨U,fill _ au,⟨?_,?_,F,fd.symm,h.fv,h.fu⟩,?_,trivial⟩,
    ⟨E,h.ed,h.ew,h.ev⟩,aw.symm,trivial⟩,⟨dw.trans hdz.symm,by simpa [dw]⟩,trivial⟩
  · exact show 1*m = meet D U by rw [one_mul,du]
  · exact show meet V U = 1*m by rw [one_mul,meet_comm,uv]
  exact show meet A V = 1*m by rw [one_mul,av]

end FracDenom.Petal
