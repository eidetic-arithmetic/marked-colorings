/-
The equality case on the support of the joined graph.
-/
import FracDenom.PlaneJumpRepair

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}

variable {i j x y : V} [Fintype V]

theorem minimum (e : Ends G a b F) (k : Independent G a b) (h : ¬ Block G a b 3)
    (t : (G ⊔ edge a b).edgeSet.ncard = 20) (z : x ∈ (G ⊔ edge a b).support) :
    3 ≤ ((G ⊔ edge a b).neighborSet x).ncard := by
  obtain ⟨f,p⟩ := project e k
  obtain ⟨i,j⟩ := degrees p h
  by_cases u : x = a
  · subst x; omega
  by_cases v : x = b
  · subst x; omega
  have w := G.deleteIncidenceSet_le x
  have l : Ends (G.deleteIncidenceSet x) a b F :=
    ⟨fun _ _ r => e.proper (w r),e.distinct,e.first,e.second⟩
  obtain ⟨g,r⟩ := project l (fun _ _ m n o q y => k _ _ (w m) (w n) (w o) (w q) (w y))
  have d := strict z
  rw [delete_comm u v] at d
  by_contra! low
  apply h
  apply repair (x := x)
  · rw [delete_comm u v]
    by_contra no
    have := count_edges r no
    omega
  · omega

theorem unique (e : Ends G a b F) (k : Independent G a b) (h : ¬ Block G a b 3)
    (t : (G ⊔ edge a b).edgeSet.ncard = 20) :
    ∃ g : V → Fin 9, g a = 0 ∧ g b = 1 ∧
      Set.BijOn g (G ⊔ edge a b).support Set.univ ∧
      ∀ x ∈ (G ⊔ edge a b).support, ∀ y ∈ (G ⊔ edge a b).support,
        (G ⊔ edge a b).Adj x y ↔ shape.Adj (g x) (g y) := by
  obtain ⟨f,p⟩ := project e k
  obtain ⟨g,i,j,o⟩ := orient p h
  have l := full_image o t
  have inj : Set.InjOn g (G ⊔ edge a b).support := by
    intro x m y n w
    by_contra ne
    have := repeated l w ne
    have := minimum e k h t m
    have := minimum e k h t n
    omega
  refine ⟨g,i,j,⟨fun _ _ => trivial,inj,?_⟩,?_⟩
  · intro u _
    obtain ⟨v,r⟩ := shape_active u
    obtain ⟨x,y,a,_,b⟩ := o r
    exact ⟨x,⟨y,b⟩,a⟩
  intro x m y n
  refine ⟨fun r => l.sends r,?_⟩
  intro r
  obtain ⟨u,v,i,j,z⟩ := o r
  rwa [← inj (show u ∈ (G ⊔ edge a b).support from ⟨v,z⟩) m i,
    ← inj (show v ∈ (G ⊔ edge a b).support from ⟨u,z.symm⟩) n j]

end FracDenom.PlaneJump
