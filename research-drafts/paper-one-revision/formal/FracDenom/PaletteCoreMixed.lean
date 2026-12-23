/-
Exact recovery on the mixed triples of the six-letter split.
-/
import FracDenom.PaletteCoreShort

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


section
variable (p : Enlarge W k F P M H L) (r : Reading H M L (deficit k P) S T R)
include r

omit [Fintype Ω] in
theorem two_sides : Split S T := ⟨size r.left,size r.right,r.sep⟩

omit [Fintype Ω] in
theorem sides_in : S ∪ T ⊆ H := union_subset (down r.left) (down r.right)

include p

theorem mixed_size : ((S ∪ T).biUnion P ∪ R).card + 4 = 6*k := by
  have u := sides_in r
  have g := p.sum_low (u.trans p.small.subset)
  rw [(two_sides r).order] at g
  rw [card_union_of_disjoint (Disjoint.mono_right r.sub (p.distinct (u.trans p.sub))),r.total]
  omega

theorem mixed_one (k' : e ∈ pairs S) (j : z ∈ T) :
    F (insert z e) ⊆ (S ∪ T).biUnion P ∪ R := by
  have i : insert z e ⊆ S ∪ T :=
    insert_subset (mem_union_right _ j) ((down k').trans subset_union_left)
  have t := tri_add (pair_mono (down r.left) k') (down r.right j)
    (fun h => disjoint_left.mp r.sep (down k' h) j)
  rw [p.recover t (r.first k' j).1]
  exact union_subset_union (biUnion_subset_biUnion_of_subset_left P i) (r.first k' j).2

theorem mixed_lists (h : g ∈ tri (S ∪ T)) (l : Live (between S T) g) :
    F g ⊆ (S ∪ T).biUnion P ∪ R := by
  obtain ⟨e,i,j⟩ := l
  obtain ⟨z,u,n,eq⟩ := pair_third (size h) (size ((two_sides r).sub i)) j
  obtain ⟨a,k',b,w,rfl⟩ := endpoints i
  simp only [mem_insert,mem_singleton,not_or] at n
  rw [eq]
  rcases mem_union.mp (down h u) with v|v
  · rw [show ({z,a,b} : Finset V) = {b,a,z} by ext; simp; tauto]
    exact mixed_one p r (in_pair k' v (Ne.symm n.1)) w
  rw [show ({z,a,b} : Finset V) = {a,b,z} by ext; simp; tauto]
  rw [union_comm S T]
  exact mixed_one p r.swap (in_pair w v (Ne.symm n.2)) k'

end

end FracDenom.PaletteCore
