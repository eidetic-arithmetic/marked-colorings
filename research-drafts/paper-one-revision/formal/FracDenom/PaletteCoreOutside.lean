/-
The intersection bound forces at least k outside names in any admissible list.
-/
import FracDenom.PaletteCoreChoice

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


theorem Sheet.force (p : Sheet W k F U J D) (j : e ∈ J) (h : N.card + 2 = 3*k)
    (a : ∀ ⦃T⦄, T ∈ tri U → Disjoint e T → Disjoint N (F T)) :
    k ≤ (N \ D).card := by
  have v : N ∩ D ⊆ core U D F e := by
    intro o i
    obtain ⟨u,r⟩ := mem_inter.mp i
    apply mem_filter.mpr
    refine ⟨r,fun T t w => ?_⟩
    have d : Disjoint e (U \ T) := Disjoint.mono_left w sdiff_disjoint.symm
    rw [← p.partition t ⟨e,j,w⟩] at r
    exact (mem_union.mp r).resolve_right
      (disjoint_left.mp (a (complement p.route.six t) d) u)
  have := card_le_card v
  have := p.small j
  have := card_sdiff_add_card_inter N D
  omega

theorem Sheet.extend (p : Sheet W k F U J D) (j : e ∈ J) (l : z ∈ W \ U) :
    insert z e ∈ tri W := by
  obtain ⟨h,n⟩ := mem_sdiff.mp l
  exact tri_add (pair_mono p.inside (p.route.sub j)) h (fun g => n (down (p.route.sub j) g))

theorem Sheet.outside (p : Sheet W k F U J D) (j : e ∈ J) (l : z ∈ W \ U) :
    k ≤ (F (insert z e) \ D).card := by
  apply p.force j (p.length (p.extend j l))
  intro T t d
  exact p.sep (p.extend j l) (p.on t) (disjoint_insert_left.mpr
    ⟨fun g => (mem_sdiff.mp l).2 (down t g),d⟩)

omit [Fintype Ω] in
theorem two_added (a : e ⊆ U) (b : f ⊆ U) (j : Disjoint e f)
    (l : x ∉ U) (r : y ∉ U) (n : x ≠ y) :
    Disjoint (insert x e) (insert y f) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨fun h => (mem_insert.mp h).elim n (fun w => l (b w)),fun h => r (a h),j⟩

theorem Sheet.apart (p : Sheet W k F U J D) (j : e ∈ J) (l : f ∈ J) (d : Disjoint e f)
    (a : x ∈ W \ U) (b : y ∈ W \ U) (n : x ≠ y) :
    Disjoint (F (insert x e)) (F (insert y f)) :=
  p.sep (p.extend j a) (p.extend l b) (two_added (down (p.route.sub j)) (down (p.route.sub l))
    d (mem_sdiff.mp a).2 (mem_sdiff.mp b).2 n)

end FracDenom.PaletteCore
