/-
All outside groups are forced, and every name occurs.
-/
import FracDenom.PaletteCoreComplete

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


abbrev Anchor (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω)
    (U : Finset V) (J : Finset (Finset V)) (D : Finset Ω) (P : V → Finset Ω) :=
  Reserve W k F U J D (W \ U) P

theorem Data.anchor (p : Data W k F) : ∃ U J D P, Anchor W k F U J D P := by
  obtain ⟨U,J,D,H,P,q⟩ := p.choose_sheet
  obtain ⟨B,r⟩ := q.complete
  exact ⟨_,_,_,_,r⟩

theorem Anchor.other (p : Anchor W k F U J D P) (n : o ∉ D) :
    ∃ y ∈ W \ U, o ∈ P y := by
  have h := p.room
  simp only [sdiff_self,bot_eq_empty,card_empty,zero_mul] at h
  have w := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
  exact mem_biUnion.mp ((mem_union.mp (w (mem_univ o))).resolve_left n)

theorem Anchor.read (p : Anchor W k F U J D P) (j : e ∈ J) (i : x ∈ W \ U) :
    F (insert x e) \ D = P x := by
  apply eq_of_subset_of_card_le _ (by rw [p.groups.size x i]; exact p.outside j i)
  intro o l
  obtain ⟨a,b⟩ := mem_sdiff.mp l
  obtain ⟨y,h,v⟩ := p.other b
  by_cases m : x = y
  · rwa [m]
  exact (disjoint_left.mp (p.avoid i j h m) a v).elim

theorem Anchor.found (p : Anchor W k F U J D P) (j : e ∈ J) (i : x ∈ W \ U) :
    P x ⊆ F (insert x e) := by
  rw [← p.read j i]; exact sdiff_subset

theorem Data.used (p : Data W k F) (o : Ω) : ∃ T ∈ tri W, o ∈ F T := by
  obtain ⟨U,J,D,P,q⟩ := p.anchor
  by_cases l : o ∈ D
  · obtain ⟨T,t,_,r⟩ := q.cover l
    exact ⟨_,q.on t,r⟩
  obtain ⟨x,i,r⟩ := q.other l
  obtain ⟨e,j⟩ := Route.start_pair q.route
  exact ⟨_,q.extend j i,q.found j i r⟩

end FracDenom.PaletteCore
