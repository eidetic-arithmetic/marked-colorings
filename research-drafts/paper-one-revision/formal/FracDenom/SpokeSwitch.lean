/-
Open the second link of a chosen rim path. Both ends are
internal and every other route remains intact.
-/
import FracDenom.SpokeDegree
import FracDenom.SpokePrice

open SimpleGraph
namespace FracDenom.Spokes
open Excess
open Ladder (Trip)
noncomputable section

variable {V Ω : Type} {G H : SimpleGraph V} {m b d k : ℕ} {l : H.edgeSet} {a c : V}

def Excludes (G : SimpleGraph V) (l : H.edgeSet) :=
  ∀ i j, G.Adj i j ↔ H.Adj i j ∧ s(i,j) ≠ l.val

theorem Excludes.switch (hac : a ≠ c) (h : ¬ G.Adj a c) :
    Excludes G (H := G ⊔ edge a c) ⟨s(a,c),Or.inr ((edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,hac⟩)⟩ := by
  intro i j
  constructor
  · intro e
    refine ⟨Or.inl e,?_⟩
    intro he
    apply h
    change s(a,c) ∈ G.edgeSet
    change s(i,j) = s(a,c) at he
    rw [← he]; exact e
  rintro ⟨he,hn⟩
  rcases he with he|he
  · exact he
  exact (hn (Sym2.eq_iff.mpr ((edge_adj ..).mp he).1)).elim

def left (m b : ℕ) (l : H.edgeSet) := (roads H m b).pt (.inr l) 1
def right (m b : ℕ) (l : H.edgeSet) := (roads H m b).pt (.inr l) 2
def opened (m b : ℕ) (l : H.edgeSet) :=
  (graph H m b).deleteEdges {s(left m b l,right m b l)}

theorem left_inner (hb : 0 < b) (l : H.edgeSet) :
    ∃ i, left m b l = Sum.inr ⟨Sum.inr l,i⟩ := by
  let i : Fin ((roads H m b).num (.inr l)) := ⟨0,show 0 < 2*b by omega⟩
  exact ⟨i,(roads H m b).interior _ i⟩

theorem right_inner (hb : 0 < b) (l : H.edgeSet) :
    ∃ i, right m b l = Sum.inr ⟨Sum.inr l,i⟩ := by
  let i : Fin ((roads H m b).num (.inr l)) := ⟨1,show 1 < 2*b by omega⟩
  exact ⟨i,(roads H m b).interior _ i⟩

theorem across (hb : 0 < b) (l : H.edgeSet) : (graph H m b).Adj (left m b l) (right m b l) :=
  (roads H m b).link (e := .inr l) (show 1 < 2*b+1 by omega)

theorem missing (m b : ℕ) (l : H.edgeSet) :
    ¬ (opened m b l).Adj (left m b l) (right m b l) :=
  fun h => (deleteEdges_adj.mp h).2 rfl

theorem restore (m : ℕ) (hb : 0 < b) (l : H.edgeSet) :
    opened m b l ⊔ edge (left m b l) (right m b l) = graph H m b := by
  ext x y
  have h := across (m := m) hb l
  rw [sup_adj,opened,deleteEdges_adj,Set.mem_singleton_iff,edge_adj]
  constructor
  · rintro (⟨he,_⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩)
    · exact he
    · exact h
    exact h.symm
  intro e
  by_cases he : s(x,y) = s(left m b l,right m b l)
  · exact Or.inr ⟨Sym2.eq_iff.mp he,e.ne⟩
  exact Or.inl ⟨e,he⟩

theorem intact {f : Route H} (hb : 0 < b) (h : f ≠ .inr l)
    (i) (hi : i < (roads H m b).len f) :
    (opened m b l).Adj ((roads H m b).pt f i) ((roads H m b).pt f (i+1)) := by
  refine deleteEdges_adj.mpr ⟨(roads H m b).link hi,?_⟩
  rw [Set.mem_singleton_iff,Sym2.eq_iff]
  obtain ⟨j,hj⟩ := left_inner (m := m) hb l
  rw [hj]
  rintro (⟨he,_⟩|⟨_,he⟩) <;> exact h ((roads H m b).inner he).1

end
end FracDenom.Spokes
