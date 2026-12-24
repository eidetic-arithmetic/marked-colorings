/-
Extending across one vertex whose neighbors cannot exhaust the palette.
-/
import FracDenom.PlaneJumpImages

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}

variable {i j x y : V} [Fintype V]


lemma repair (p : HasFold (G.deleteIncidenceSet x) s n)
    (q : (G.neighborSet x).ncard*s+s ≤ n) :
    HasFold G s n := by
  classical
  obtain ⟨Ω,i,rfl,⟨g⟩⟩ := p
  let D := {y | G.Adj x y}
  let S := (D : Set V).toFinset
  have c : #S = (G.neighborSet x).ncard := by rw [Set.ncard_eq_toFinset_card']; rfl
  let M := S.biUnion g.colors
  have u : #M ≤ #S*s := by
    apply card_biUnion_le.trans
    simp [g.size]
  obtain ⟨A,v,j⟩ := exists_subset_card_eq (show s ≤ #(univ \ M) by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    rw [c] at u
    omega)
  have e (y) (a : G.Adj x y) : Disjoint A (g.colors y) :=
    sdiff_disjoint.mono v (subset_biUnion_of_mem g.colors (by simpa [S,D] using a))
  let L (z) := if z = x then A else g.colors z
  refine ⟨_,inferInstance,rfl,⟨⟨L,?_,?_⟩⟩⟩
  · intro y
    unfold L
    split <;> simp [j,g.size]
  intro u v a
  by_cases l : u = x
  · subst u
    simpa [L,a.ne.symm] using e v a
  by_cases r : v = x
  · subst v
    simpa [L,l] using (e u a.symm).symm
  simpa [L,l,r] using g.separate (deleteIncidenceSet_adj.mpr ⟨a,l,r⟩)

lemma strict (p : x ∈ G.support) :
    (G.deleteIncidenceSet x).edgeSet.ncard < G.edgeSet.ncard := by
  obtain ⟨y,u⟩ := (show ∃ y, G.Adj x y from p)
  refine Set.ncard_lt_ncard ?_
  refine ⟨edgeSet_mono (G.deleteIncidenceSet_le x),?_⟩
  intro v
  have h : (G.deleteIncidenceSet x).Adj x y := v (show s(x,y) ∈ G.edgeSet from u)
  exact (deleteIncidenceSet_adj.mp h).2.1 rfl

omit [Fintype V] in
lemma delete_comm (u : x ≠ a) (v : x ≠ b) :
    (G ⊔ edge a b).deleteIncidenceSet x = G.deleteIncidenceSet x ⊔ edge a b := by
  ext i j
  simp only [deleteIncidenceSet_adj,sup_adj,edge_adj]
  grind

end FracDenom.PlaneJump
