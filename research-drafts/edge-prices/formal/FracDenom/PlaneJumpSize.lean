/-
A bound from the image of the neighborhood and a bound from the image of the edge set.
-/
import FracDenom.PlaneJumpRequired

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


variable [Fintype V]

lemma image_degree (v : V) (i : Fin 9) (D : Finset (Fin 9))
    (h : ∀ x, f x = i ↔ x = v)
    (q : ∀ j ∈ D, Present G f (i,j) ∨ Present G f (j,i)) : #D ≤ (G.neighborSet v).ncard := by
  have sub : (D : Set (Fin 9)) ⊆ f '' G.neighborSet v := by
    intro j e
    rcases q j e with ⟨x,y,l,r,t⟩ | ⟨x,y,l,r,t⟩
    · rw [(h x).mp l] at t
      exact ⟨y,t,r⟩
    rw [(h y).mp r] at t
    exact ⟨x,t.symm,l⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard sub).trans (Set.ncard_image_le (Set.toFinite _))

theorem degrees (p : Projection G a b f) (h : ¬ Block G a b 3) :
    5 ≤ ((G ⊔ edge a b).neighborSet a).ncard ∧ 5 ≤ ((G ⊔ edge a b).neighborSet b).ncard := by
  let A : Finset (Fin 9) := {1,3,5,7,8}
  let B : Finset (Fin 9) := {0,4,6,7,8}
  have u := (required p h).1
  have v (i j) (t : (i,j) ∈ essential ∨ (j,i) ∈ essential) :=
    Or.imp (u (i,j)) (u (j,i)) t
  rw [← show #A = 5 by decide]
  have e : #A = #B := by decide
  exact ⟨image_degree _ 0 A p.first (fun i hi =>
    v 0 i ((by decide : ∀ i ∈ A, (0,i) ∈ essential ∨ (i,0) ∈ essential) i hi)),
    e.le.trans (image_degree _ 1 B p.second (fun i hi =>
      v 1 i ((by decide : ∀ i ∈ B, (1,i) ∈ essential ∨ (i,1) ∈ essential) i hi)))⟩

def tags (D : List Pair) : Finset (Sym2 (Fin 9)) :=
  (D.map (fun p => s(p.1,p.2))).toFinset

lemma many_edges {D : List Pair} (u : ∀ e ∈ D, Present G f e) : #(tags D) ≤ G.edgeSet.ncard := by
  have t : (tags D : Set (Sym2 (Fin 9))) ⊆ Sym2.map f '' G.edgeSet := by
    intro e h
    obtain ⟨p,w,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨i,j,l,r,b⟩ := u p w
    exact ⟨s(i,j),b,by simp [l,r]⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard t).trans (Set.ncard_image_le (Set.toFinite _))

theorem count_edges (p : Projection G a b f) (h : ¬ Block G a b 3) :
    20 ≤ (G ⊔ edge a b).edgeSet.ncard := by
  obtain ⟨u,k|k⟩ := required p h
  · have t : #(tags ((2,7)::essential)) = 20 := by decide +kernel
    rw [← t]
    exact many_edges (f := f) (by simpa using And.intro k u)
  have t : #(tags ((2,8)::essential)) = 20 := by decide +kernel
  rw [← t]
  exact many_edges (f := f) (by simpa using And.intro k u)

end FracDenom.PlaneJump
