/-
Degree at internal vertices and at each end of a route.
-/
import FracDenom.RoadGraph

open SimpleGraph
namespace FracDenom.Roads

variable {V E : Type} (R : Roads V E)

theorem inner_neighbors (e : E) (i : Fin (R.num e)) :
    R.graph.neighborSet (.inr ⟨e,i⟩) ⊆ {R.pt e i.val,R.pt e (i.val+2)} := by
  rintro y ⟨f,j,_,⟨h,rfl⟩|⟨h,rfl⟩⟩
  · obtain ⟨rfl,rfl⟩ := R.inner h.symm
    exact Or.inr rfl
  obtain ⟨rfl,hj⟩ := R.inner h.symm
  rw [show j = i.val by omega]
  exact Or.inl rfl

theorem inner_degree (e : E) (i : Fin (R.num e)) :
    (R.graph.neighborSet (.inr ⟨e,i⟩)).ncard ≤ 2 :=
  (Set.ncard_le_ncard (R.inner_neighbors e i)).trans
    ((Set.ncard_insert_le ..).trans (by simp))

open Classical in
noncomputable def next (x : V) (e : E) :=
  if R.src e = x then R.pt e 1 else R.pt e (R.num e)

theorem incident {x : V} {y : R.Site} (h : R.graph.Adj (.inl x) y) :
    ∃ e, (R.src e = x ∨ R.dst e = x) ∧ R.next x e = y := by
  obtain ⟨e,j,hj,⟨h,rfl⟩|⟨h,rfl⟩⟩ := h
  · rcases R.old hj.le h.symm with ⟨rfl,hx⟩|⟨h',_⟩
    · exact ⟨e,Or.inl hx,by simp [next,hx]⟩
    omega
  rcases R.old hj h.symm with ⟨h',_⟩|⟨h',hx⟩
  · omega
  have hn : R.src e ≠ x := fun he => R.ne e (he.trans hx.symm)
  rw [len] at h'
  exact ⟨e,Or.inr hx,by simp [next,hn,show j = R.num e by omega]⟩

end FracDenom.Roads
