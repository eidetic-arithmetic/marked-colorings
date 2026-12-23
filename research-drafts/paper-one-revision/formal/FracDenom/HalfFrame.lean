/-
The open end has at most five incident edges per vertex.
A new piece adds at most four to each end.
-/
import FracDenom.HalfRank
import FracDenom.HalfPath
import FracDenom.SeamDegree

open SimpleGraph
namespace FracDenom.Halves
open Seam Theta

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}

structure Frame (G : SimpleGraph V) (a b : V) : Prop where
  ne : a ≠ b
  missing : ¬ G.Adj a b
  order : 3 ≤ Fintype.card V
  survives : Survives G
  degree : DegLE G 9
  first : (G.neighborSet a).ncard ≤ 5
  second : (G.neighborSet b).ncard ≤ 5

theorem begin_frame : Frame opener 0 1 := by
  have hd : ∀ i, checkDegree openerEdges i ≤ 5 := by decide
  have hh : DegLE opener 5 := fun i => (Seam.degree i).trans (hd i)
  exact ⟨by decide,by decide,by decide,opener_survives,fun i => (hh i).trans (by decide),hh 0,hh 1⟩

theorem cell_degree : DegLE cell 5 := by
  have hd : ∀ i, checkDegree cellEdges i ≤ 5 := by decide +kernel
  exact fun i => (Seam.degree i).trans (hd i)

theorem Frame.next (h : Frame G a b) :
    Frame (attach G h.ne) (link h.ne 20 2) (link h.ne 20 3) := by
  have ha : (cell.neighborSet 0).ncard ≤ 4 := (Seam.degree _).trans (by decide)
  have hb : (cell.neighborSet 1).ncard ≤ 4 := (Seam.degree _).trans (by decide)
  refine ⟨(link h.ne 20).injective.ne (by decide),?_,?_,?_,?_,?_,?_⟩
  · exact fun g => (show ¬ cell.Adj 2 3 by decide) (at_new g (by decide) (by decide))
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · exact Seam.survives h.survives h.order h.ne (survive_mono cell_survives le_sup_left)
      (by decide)
  · exact limit h.ne h.degree (fun i => (cell_degree i).trans (by decide))
      (Nat.add_le_add h.first ha) (Nat.add_le_add h.second hb)
  · exact (fresh_degree G h.ne (n := 20) cell (i := 2) (by decide) (by decide)).trans
      (cell_degree _)
  · exact (fresh_degree G h.ne (n := 20) cell (i := 3) (by decide) (by decide)).trans
      (cell_degree _)

theorem cap_le : endcap ⊔ edge 2 1 ≤ completed := by
  intro i j e
  rcases e with he|he
  · rcases he with g|g
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ g))
    · exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ g))
  rcases ((edge_adj ..).mp he).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem cap_degree : DegLE (endcap ⊔ edge 2 1) 3 ∧
    ((endcap ⊔ edge 2 1).neighborSet 1).ncard ≤ 2 := by
  have hd : ∀ i, checkDegree ((0,1)::(2,1)::endcapEdges) i ≤ 3 := by decide
  have hh : DegLE completed 3 := fun i => (Seam.degree i).trans (hd i)
  exact ⟨DegLE.mono cap_le hh,(Set.ncard_le_ncard (show
    (endcap ⊔ edge 2 1).neighborSet 1 ⊆ completed.neighborSet 1 from
      fun _ h => cap_le h)).trans ((Seam.degree _).trans (by decide))⟩

structure Closed (G : SimpleGraph V) (x y : V) : Prop where
  ne : x ≠ y
  missing : ¬ G.Adj x y
  order : 3 ≤ Fintype.card V
  survives : Survives (G ⊔ edge x y)
  degree : DegLE (G ⊔ edge x y) 9
  first : ((G ⊔ edge x y).neighborSet x).ncard ≤ 7
  second : ((G ⊔ edge x y).neighborSet y).ncard ≤ 7

theorem Frame.close (h : Frame G a b) :
    Closed (finish G h.ne) (link h.ne 5 2) (link h.ne 5 1) := by
  have hx : (2 : Fin 7) ≠ 1 := by decide
  obtain ⟨hd,hy⟩ := cap_degree
  refine ⟨(link h.ne 5).injective.ne hx,?_,?_,?_,?_,?_,?_⟩
  · exact fun g => (show ¬ endcap.Adj 2 1 by decide) (at_new g (by decide) hx)
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  all_goals rw [finish,← plus_edge _ _ _ hx]
  · exact Seam.survives h.survives h.order h.ne cap_survives (by decide)
  · exact limit h.ne h.degree (fun i => (hd i).trans (by decide))
      ((Nat.add_le_add h.first (hd 0)).trans (by decide))
      ((Nat.add_le_add h.second hy).trans (by decide))
  · exact (fresh_degree _ _ _ (by decide) hx).trans ((hd _).trans (by decide))
  · exact (common_degree G h.ne _ (i := 1) (x := b) rfl).trans (Nat.add_le_add h.second hy)

theorem Closed.pad (h : Closed G a b) (n : ℕ) :
    TwoConnected (Ear.graph G a b n) ∧
    TwoConnected (Ear.graph G a b n ⊔ edge (.inl a) (.inl b)) ∧
    DegLE (Ear.graph G a b n ⊔ edge (.inl a) (.inl b)) 9 := by
  have hs := h.survives.detour h.order h.ne n
  have ho : 3 ≤ Fintype.card (Ear.Vertex V n) := by
    rw [Fintype.card_sum]; exact h.order.trans (Nat.le_add_right ..)
  refine ⟨hs.full ho,(survive_mono hs le_sup_left).full ho,?_⟩
  rw [← Ear.graph_join _ _ _ _ h.ne]
  exact detour_degree (D := 7) h.degree n h.first h.second

end FracDenom.Halves
