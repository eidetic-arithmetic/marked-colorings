/-
A pair of witness triples controls the entire intersection through a crossing pair.
-/
import FracDenom.PaletteCoreMixed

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


theorem Enlarge.shared (p : Enlarge W k F P M H L) (h : e ∈ tri H) (j : f ∈ tri H)
    (u : e ∩ f ⊆ g) :
    F e ∩ F f ⊆ g.biUnion P ∪ (occ M L e ∩ occ M L f) := by
  intro o i
  obtain ⟨l,m⟩ := mem_inter.mp i
  by_cases a : o ∈ M
  · have v (T) (t : T ∈ tri H) (w : o ∈ F T) : o ∈ occ M L T :=
      (mem_union.mp (p.lists t w)).resolve_left (disjoint_right.mp
        (p.distinct ((down t).trans p.sub)) a)
    exact mem_union_right _ (mem_inter.mpr ⟨v e h l,v f j m⟩)
  obtain ⟨x,_,r⟩ := mem_biUnion.mp ((mem_union.mp (p.lists h l)).resolve_right
    (fun k => a (occ_iff.mp k).1))
  have y := (p.through r).2
  exact mem_union_left _ (mem_biUnion.mpr ⟨x,u (mem_inter.mpr
    ⟨y _ (tri_mono p.sub h) l,y _ (tri_mono p.sub j) m⟩),r⟩)

theorem crossing (p : Enlarge W k F P M H L) (r : Reading H M L (deficit k P) S T R)
    (D : Finset Ω) (j : e ∈ between S T) :
    (core (S ∪ T) D F e).card + 2 ≤ 2*k := by
  obtain ⟨a,i,b,l,rfl⟩ := endpoints j
  obtain ⟨x,u,n,y,v,m,g⟩ := r.check i l
  have ab : a ≠ b := fun h => disjoint_left.mp r.sep i (h.symm ▸ l)
  have xy : x ≠ y := fun h => disjoint_left.mp r.sep u (h.symm ▸ v)
  have first := tri_add (pair_mono (subset_union_left (s₂:=T)) (in_pair i u n.symm))
    (mem_union_right _ l) (by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ab.symm,fun h => disjoint_left.mp r.sep u (h ▸ l)⟩)
  have last := tri_add (pair_mono (subset_union_right (s₁:=S)) (in_pair l v m.symm))
    (mem_union_left _ i) (by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ab,fun h => disjoint_left.mp r.sep i (h.symm ▸ v)⟩)
  have h := sides_in r
  have c : core (S ∪ T) D F {a,b} ⊆ F {b,a,x} ∩ F {a,b,y} :=
    subset_inter (core_sub first (by simp [insert_subset_iff]))
      (core_sub last (by simp [insert_subset_iff]))
  have t : ({b,a,x} : Finset V) ∩ {a,b,y} ⊆ {a,b} := by
    intro z
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  have bnd := (card_le_card (c.trans (p.shared (tri_mono h first) (tri_mono h last) t))).trans
    (card_union_le ..)
  have q := p.sum_low ((down ((two_sides r).sub j)).trans (h.trans p.small.subset))
  rw [card_pair ab,sum_pair ab] at q
  omega

end FracDenom.PaletteCore
