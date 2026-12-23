/-
If there are at most six low letters, complete them to a six-set.
-/
import FracDenom.PaletteCoreSheet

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


theorem Labels.restrict (p : Labels W k F P M) (l : U ⊆ W) (t : T ∈ tri U) :
    F T ⊆ U.biUnion P ∪ M := by
  intro o i
  by_cases j : o ∈ W.biUnion P
  · obtain ⟨x,_,m⟩ := mem_biUnion.mp j
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,down t ((p.through m).2 _ (tri_mono l t) i),m⟩)
  rw [p.rest]
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,j⟩)

theorem Labels.price (p : Labels W k F P M) (l : U ⊆ W) (s : U.card = 6)
    (h : low W k P ⊆ U) : M.card + (U.biUnion P).card + 4 = 6*k := by
  obtain ⟨T,a,b⟩ := exists_subset_card_eq (by rw [s]; decide : 3 ≤ U.card)
  have u : T ∈ tri U := mem_powersetCard.mpr ⟨a,b⟩
  have v := complement s u
  have t := tri_mono l u
  have r := tri_mono l v
  have i := card_le_card (union_subset (p.restrict l u) (p.restrict l v))
  rw [card_union_of_disjoint (p.sep t r sdiff_disjoint.symm),
    card_union_of_disjoint (p.distinct l)] at i
  have := p.length t
  have := p.length r
  have j := p.upper l h
  rw [s] at j
  omega

theorem Labels.short (p : Labels W k F P M) (h : (low W k P).card ≤ 6) :
    ∃ U J D H, Partial W k F U J D H P := by
  obtain ⟨U,i,l,s⟩ := exists_subsuperset_card_eq
    (show low W k P ⊆ W from filter_subset ..) h (le_trans (by decide) p.wide)
  let D := U.biUnion P ∪ M
  obtain ⟨J,g,r⟩ := (p.toLists.sub l).route D s
  have a := p.price l s i
  have b : D.card + 4 = 6*k := by
    unfold D
    rw [card_union_of_disjoint (p.distinct l)]
    omega
  exact ⟨U,J,D,U,⟨p.toData,l,g,b,fun _ t _ => p.restrict l t,fun e j => r e j⟩,
    Subset.rfl,l,by omega,Or.inl rfl,p.full l i (by rw [s,a]),fun _ _ _ t => p.avoid t⟩

end FracDenom.PaletteCore
