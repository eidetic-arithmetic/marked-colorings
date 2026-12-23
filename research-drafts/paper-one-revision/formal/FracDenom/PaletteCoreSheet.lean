/-
The part of an optimal coloring that can be read on six letters.
-/
import FracDenom.PaletteCoreEnlarge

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


structure Sheet (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω)
    (U : Finset V) (J : Finset (Finset V)) (D : Finset Ω) [Fintype Ω] : Prop
    extends Data W k F where
  inside : U ⊆ W
  route : Route U J
  pool : D.card + 4 = 6*k
  active : ∀ ⦃T⦄, T ∈ tri U → Live J T → F T ⊆ D
  small : ∀ ⦃e⦄, e ∈ J → (core U D F e).card + 2 ≤ 2*k

structure Partial (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω)
    (U : Finset V) (J : Finset (Finset V)) (D : Finset Ω)
    (H : Finset V) (P : V → Finset Ω) [Fintype Ω] : Prop
    extends Sheet W k F U J D where
  sub : U ⊆ H
  letters : H ⊆ W
  cap : H.card ≤ 8
  extra : H = U ∨ Linked J
  groups : Groups (W \ H) k P
  avoid : ∀ ⦃z⦄, z ∈ W \ H → ∀ ⦃T⦄, T ∈ tri W → z ∉ T → Disjoint (F T) (P z)

theorem Sheet.on (p : Sheet W k F U J D) (t : T ∈ tri U) : T ∈ tri W :=
  tri_mono p.inside t

theorem Sheet.partition (p : Sheet W k F U J D) (t : T ∈ tri U) (h : Live J T) :
    F T ∪ F (U \ T) = D := by
  have l := complement p.route.six t
  apply eq_of_subset_of_card_le
    (union_subset (p.active t h) (p.active l (p.route.opposite t h)))
  rw [card_union_of_disjoint (p.sep (p.on t) (p.on l) sdiff_disjoint.symm)]
  have := p.pool
  have := p.length (p.on t)
  have := p.length (p.on l)
  omega

omit [Fintype Ω] in
theorem Route.start_pair (p : Route U J) : J.Nonempty := by
  obtain ⟨_,i,g⟩ := p.circuit
  exact g.start.mono i

theorem Sheet.cover (p : Sheet W k F U J D) (i : o ∈ D) :
    ∃ T ∈ tri U, Live J T ∧ o ∈ F T := by
  obtain ⟨e,k⟩ := Route.start_pair p.route
  have l := p.route.sub k
  obtain ⟨T,a,b,c⟩ := exists_subsuperset_card_eq (down l)
    (show e.card ≤ 3 by rw [size l]; decide) (show 3 ≤ U.card by rw [p.route.six]; decide)
  have t : T ∈ tri U := mem_powersetCard.mpr ⟨b,c⟩
  have h : Live J T := ⟨e,k,a⟩
  rw [← p.partition t h] at i
  rcases mem_union.mp i with j|j
  · exact ⟨_,t,h,j⟩
  exact ⟨_,complement p.route.six t,p.route.opposite t h,j⟩

end FracDenom.PaletteCore
