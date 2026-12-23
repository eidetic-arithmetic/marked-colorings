/-
Choice of a common palette on six letters, with at most two exceptional letters outside.
-/
import FracDenom.PaletteCoreBounds

open Finset
namespace FracDenom.PaletteCore

open Triples TripleLoad FourPairs SixRoutes
open EdgeGrid (pairs between in_pair second)
open Doubling (Groups)
open scoped Classical
variable {V Ω : Type} {U W T S H Z e f g l : Finset V}
variable {J Q : Finset (Finset V)} {a b x y z w : V} {k : ℕ}
variable {F F' : Finset V → Finset Ω} {P B : V → Finset Ω} {D R N M : Finset Ω} {o : Ω}
variable {L : Ω → Finset (Finset V)} {d : V → ℕ}
variable [Fintype Ω]


theorem Enlarge.partial_sheet (p : Enlarge W k F P M H L) :
    ∃ U J D, Partial W k F U J D H P := by
  obtain ⟨S,T,R,r⟩ := FourPairs.read p.load
  have g := (two_sides r).regular
  have t := sides_in r
  have n : H.card ≤ 8 := by
    rcases p.load.options with i|i <;> omega
  exact ⟨_,_,_,⟨p.toData,t.trans p.sub,g.toRoute,mixed_size p r,
    fun _ i => mixed_lists p r i,fun _ j => crossing p r _ j⟩,
    t,p.sub,n,Or.inr g.link,p.groups,fun _ _ _ i => p.avoid i⟩

theorem Data.choose_sheet (p : Data W k F) :
    ∃ U J D H P, Partial W k F U J D H P := by
  obtain ⟨P,M,q⟩ := p.labels
  by_cases h : (low W k P).card ≤ 6
  · obtain ⟨U,J,D,H,r⟩ := q.short h
    exact ⟨_,_,_,_,_,r⟩
  obtain ⟨L,r⟩ := q.enlarge (by omega)
  obtain ⟨U,J,D,l⟩ := r.partial_sheet
  exact ⟨_,_,_,_,_,l⟩

end FracDenom.PaletteCore
