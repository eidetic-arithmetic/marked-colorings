/-
Equality of edge counts gives bijectivity on edges. A repeated position has limited total degree.
-/
import FracDenom.PlaneJumpPattern

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}

variable {i j x y : V} [Fintype V]


omit [Fintype V] in
lemma included (h : Over G f) : shape.edgeSet ⊆ Sym2.map f '' G.edgeSet := by
  intro e
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro w
    obtain ⟨x,y,p,q,v⟩ := h w
    exact ⟨s(x,y),v,by simp [p,q]⟩

structure FullImage (G : SimpleGraph V) (f : V → Fin 9) : Prop where
  onto : Over G f
  exactEdges : Sym2.map f '' G.edgeSet = shape.edgeSet
  distinct : Set.InjOn (Sym2.map f) G.edgeSet

lemma full_image (h : Over G f) (t : G.edgeSet.ncard = 20) : FullImage G f := by
  have e := Set.eq_of_subset_of_ncard_le (included h)
    ((Set.ncard_image_le (Set.toFinite _)).trans_eq (t.trans shape_edges.symm))
  exact ⟨h,e.symm,Set.injOn_of_ncard_image_eq (by rw [← e,shape_edges,t])⟩

omit [Fintype V] in
lemma FullImage.sends (h : FullImage G f) (v : G.Adj x y) : shape.Adj (f x) (f y) := by
  change s(f x,f y) ∈ shape.edgeSet
  rw [← h.exactEdges]
  exact ⟨s(x,y),v,rfl⟩

omit [Fintype V] in
lemma FullImage.local (h : FullImage G f) (p : f x = f y) (u : G.Adj x i)
    (v : G.Adj y j) (w : f i = f j) : x = y ∧ i = j := by
  have l : s(x,i) = s(y,j) := h.distinct u v (by simp [p,w])
  rcases Sym2.eq_iff.mp l with e|⟨_,rfl⟩
  · exact e
  exact ((h.sends u).ne p).elim

theorem repeated (h : FullImage G f) (p : f x = f y) (ne : x ≠ y) :
    (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ 5 := by
  have e (x) : Set.InjOn f (G.neighborSet x) := by
    intro i a j b t
    exact (h.local rfl a b t).2
  have v : Disjoint (f '' G.neighborSet x) (f '' G.neighborSet y) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨i,l,rfl⟩ ⟨j,k,t⟩
    exact ne (h.local p l k t.symm).1
  have s (x) : f '' G.neighborSet x ⊆ shape.neighborSet (f x) := by
    rintro _ ⟨i,q,rfl⟩
    exact h.sends q
  rw [← (e x).ncard_image,← (e y).ncard_image,← Set.ncard_union_eq v]
  exact (Set.ncard_le_ncard (Set.union_subset (s x) (by rw [p]; exact s y))).trans
    (shape_degree (f x))

end FracDenom.PlaneJump
