/-
From the real lists to an abstract covering problem. Equality recovers the real list.
-/
import FracDenom.PaletteCoreCharges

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


structure Enlarge (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω) (P : V → Finset Ω)
    (M : Finset Ω) (H : Finset V) (L : Ω → Finset (Finset V)) [Fintype Ω] : Prop
    extends Labels W k F P M where
  small : H = low W k P
  many : 7 ≤ H.card
  closed : ∀ o ∈ M, Full H (L o)
  extend : ∀ o ∈ M, cut (support W F o) H ⊆ L o

theorem Labels.enlarge (p : Labels W k F P M) (h : 7 ≤ (low W k P).card) :
    ∃ L, Enlarge W k F P M (low W k P) L := by
  choose! L s t using fun o (k' : o ∈ M) => (p.free k').restrict (by omega : 4 ≤ (low W k P).card)
  exact ⟨L,p,rfl,h,t,s⟩

theorem Enlarge.sub (p : Enlarge W k F P M H L) : H ⊆ W := by
  rw [p.small]; exact filter_subset ..

theorem Enlarge.lists (p : Enlarge W k F P M H L) (t : T ∈ tri H) :
    F T ⊆ T.biUnion P ∪ occ M L T := by
  have l := tri_mono p.sub t
  intro o h
  by_cases a : o ∈ M
  · exact mem_union_right _ (occ_iff.mpr
      ⟨a,p.extend o a (mem_inter.mpr ⟨mem_filter.mpr ⟨l,h⟩,t⟩)⟩)
  have r : o ∈ W.biUnion P := by
    by_contra b
    exact a (p.rest.symm ▸ mem_sdiff.mpr ⟨mem_univ _,b⟩)
  obtain ⟨x,_,i⟩ := mem_biUnion.mp r
  exact mem_union_left _ (mem_biUnion.mpr ⟨x,(p.through i).2 _ l h,i⟩)

theorem Enlarge.sizes (p : Enlarge W k F P M H L) (t : T ∈ tri H) :
    (T.biUnion P).card + need (deficit k P) T = (F T).card := by
  have v := p.sum_low ((down t).trans p.small.subset)
  rw [size t] at v
  have := p.length (tri_mono p.sub t)
  unfold need
  omega

theorem Enlarge.load (p : Enlarge W k F P M H L) : Load H M L (deficit k P) := by
  refine ⟨p.many,p.closed,?_,?_⟩
  · intro e g
    have d := (card_le_card (p.lists g)).trans (card_union_le ..)
    rw [← p.sizes g] at d
    exact Nat.le_of_add_le_add_left d
  have := p.upper p.sub p.small.symm.subset
  have := p.sum_low p.small.subset
  omega

theorem Enlarge.groups (p : Enlarge W k F P M H L) : Groups (W \ H) k P := by
  apply p.full p.sub p.small.symm.subset
  have := p.load.sizes.1
  have := p.sum_low p.small.subset
  omega

theorem Enlarge.recover (p : Enlarge W k F P M H L) (h : T ∈ tri H)
    (q : (occ M L T).card = need (deficit k P) T) :
    F T = T.biUnion P ∪ occ M L T :=
  eq_of_subset_of_card_le (p.lists h)
    ((card_union_le ..).trans (by rw [q,p.sizes h]))

end FracDenom.PaletteCore
