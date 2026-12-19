/-
The terminal of a tail may move to a new leaf. The completed
terminal pair stays in a bag of a width two decomposition.
-/
import FracDenom.TwoLeaf

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j : V}

theorem leaf_width (h : TreewidthLE (G ⊔ edge i j) 2) :
    TreewidthLE (leaf G i ⊔ edge none (some j)) 2 := by
  classical
  obtain ⟨ι,t,D,hD⟩ := h
  obtain ⟨a,ha⟩ := together D
  let b : Option ι → Finset (Option V)
    | none => {none,some i,some j}
    | some x => (D.bag x).map (inc V)
  have hb (x : ι) (v : V) : some v ∈ b (some x) ↔ v ∈ D.bag x := by simp [b,inc]
  refine ⟨Option ι,inferInstance,⟨leaf D.tree a,leaf_tree D.isTree a,b,?_,?_,?_⟩,?_⟩
  · rintro (_|v)
    · exact ⟨none,by simp [b]⟩
    obtain ⟨x,hx⟩ := D.vertex v
    exact ⟨some x,(hb _ _).mpr hx⟩
  · intro x y he
    rcases he with h|h
    · cases x <;> cases y
      · exact (h.ne rfl).elim
      · obtain rfl := tip.mp h; exact ⟨none,by simp [b]⟩
      · obtain rfl := at_tip.mp h; exact ⟨none,by simp [b]⟩
      · obtain ⟨k,h₁,h₂⟩ := D.edge _ _ (Or.inl (old.mp h))
        exact ⟨some k,(hb _ _).mpr h₁,(hb _ _).mpr h₂⟩
    · rcases (edge_adj .. |>.mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨none,by simp [b]⟩
  · rintro (_|v)
    · have hh : {x | none ∈ b x} = {none} := by
        ext (_|x) <;> simp [b,inc]
      rw [hh]
      exact Preconnected.of_subsingleton
    · refine leaf_subset (D.connected v) (fun x => hb x v) ?_
      simp only [Set.mem_ofPred_eq]
      intro hv
      apply ha
      simpa [b] using hv
  · rintro (_|x)
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))
    · simpa [b] using hD x

def Small (G : SimpleGraph V) (i j : V) :=
  DegLE G 3 ∧ (G.neighborSet i).ncard ≤ 2 ∧ (G.neighborSet j).ncard ≤ 2

theorem Small.join (h : Small G i j) [Finite V] : DegLE (G ⊔ edge i j) 3 := by
  intro x
  by_cases hi : x = i
  · subst x
    have hs : (G ⊔ edge i j).neighborSet i ⊆ insert j (G.neighborSet i) := by
      intro y he
      rcases he with e|e
      · exact .inr e
      · rcases (edge_adj .. |>.mp e).1 with ⟨_,h⟩|⟨h,rfl⟩
        · exact .inl h
        · exact .inl h
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le _ _).trans (by have := h.2.1; omega))
  by_cases hj : x = j
  · subst x
    have hs : (G ⊔ edge i j).neighborSet j ⊆ insert i (G.neighborSet j) := by
      intro y he
      rcases he with e|e
      · exact .inr e
      · rcases (edge_adj .. |>.mp e).1 with ⟨h,rfl⟩|⟨_,h⟩
        · exact .inl h
        · exact .inl h
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le _ _).trans (by have := h.2.2; omega))
  refine (Set.ncard_le_ncard (t := G.neighborSet x) ?_).trans (h.1 x)
  intro y he
  rcases he with e|e
  · exact e
  rcases (edge_adj .. |>.mp e).1 with ⟨h,_⟩|⟨h,_⟩
  · exact (hi h).elim
  · exact (hj h).elim

theorem Small.leaf [Finite V] (h : Small G i j) (he : i ≠ j) :
    Small (Two.leaf G i) none (some j) := by
  have ht : ((Two.leaf G i).neighborSet none).ncard ≤ 2 := by
    have hs : (Two.leaf G i).neighborSet none ⊆ {some i} := by
      rintro (_|x) e
      · exact ((show (Two.leaf G i).Adj none none from e).ne rfl).elim
      · rw [tip.mp e]; rfl
    exact (Set.ncard_le_ncard hs).trans (by simp)
  have ho (x : V) (hx : i ≠ x) :
      ((Two.leaf G i).neighborSet (some x)).ncard ≤ (G.neighborSet x).ncard := by
    have hs : (Two.leaf G i).neighborSet (some x) ⊆ some '' G.neighborSet x := by
      rintro (_|y) e
      · exact (hx (at_tip.mp e)).elim
      · exact ⟨y,old.mp e,rfl⟩
    exact (Set.ncard_le_ncard hs).trans (Set.ncard_image_le (Set.toFinite _))
  refine ⟨?_,ht,(ho j he).trans h.2.2⟩
  rintro (_|x)
  · exact ht.trans (by decide)
  by_cases e : i = x
  · subst x
    have hs : (Two.leaf G i).neighborSet (some i) ⊆ insert none (some '' G.neighborSet i) := by
      rintro (_|y) e'
      · exact .inl rfl
      · exact .inr ⟨y,old.mp e',rfl⟩
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_image_le (Set.toFinite _)).trans h.2.1)))
  · exact (ho x e).trans (h.1 x)

end FracDenom.Two
