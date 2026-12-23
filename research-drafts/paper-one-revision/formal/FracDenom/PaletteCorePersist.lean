/-
The same palette, selected pairs, and groups are valid in every cross-disjoint copy.
-/
import FracDenom.PaletteCoreAnchor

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


def Across (W : Finset V) (F F' : Finset V → Finset Ω) :=
  ∀ ⦃e⦄, e ∈ tri W → ∀ ⦃f⦄, f ∈ tri W → Disjoint e f → Disjoint (F e) (F' f)

theorem Anchor.stable (p : Anchor W k F U J D P) (q : Data W k F') (a : Across W F F')
    (t : T ∈ tri U) (h : Live J T) : F' T = F T := by
  apply eq_of_subset_of_card_le
  · intro o i
    by_cases g : o ∈ D
    · rw [← p.partition t h] at g
      exact (mem_union.mp g).resolve_right (disjoint_right.mp
        (a (p.on (complement p.route.six t)) (p.on t) sdiff_disjoint) i)
    obtain ⟨x,l,f⟩ := p.other g
    obtain ⟨e,j,s⟩ := p.route.opposite t h
    have d : Disjoint (insert x e) T := disjoint_insert_left.mpr
      ⟨fun b => (mem_sdiff.mp l).2 (down t b),Disjoint.mono_left s sdiff_disjoint⟩
    exact (disjoint_right.mp (a (p.extend j l) (p.on t) d) i (p.found j l f)).elim
  have := p.length (p.on t)
  have := q.length (p.on t)
  omega

theorem Anchor.relay (p : Anchor W k F U J D P) (q : Data W k F') (a : Across W F F') :
    Anchor W k F' U J D P := by
  refine ⟨⟨q,p.inside,p.route,p.pool,?_,?_⟩,Subset.rfl,p.groups,p.clean,?_⟩
  · intro T t h
    rw [p.stable q a t h]
    exact p.active t h
  · intro e j
    have b : core U D F' e ⊆ core U D F e := by
      intro o i
      obtain ⟨l,g⟩ := mem_filter.mp i
      refine mem_filter.mpr ⟨l,fun T t h => ?_⟩
      rw [← p.stable q a t ⟨e,j,h⟩]
      exact g _ t h
    exact le_trans (Nat.add_le_add_right (card_le_card b) 2) (p.small j)
  intro x i e j y l n
  obtain ⟨f,r,s⟩ := p.route.next j
  have d := two_added (down (p.route.sub j)) (down (p.route.sub r))
    s (mem_sdiff.mp i).2 (mem_sdiff.mp l).2 n
  exact Disjoint.mono_right (p.found r l) (a (p.extend r l) (p.extend j i) d.symm).symm

end FracDenom.PaletteCore
