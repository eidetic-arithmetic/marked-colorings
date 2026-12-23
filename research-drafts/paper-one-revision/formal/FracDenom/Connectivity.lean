/-
Connectivity and triangle coverage for trial graphs and their incidence chains.
-/
import FracDenom.PortGeometry

open SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.PortChain
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma root_reachable (v : V) (j : Fin (slots G v + 1)) :
    (graph G).Reachable (first G v) (root G v j) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ i ih =>
    have hl := root_adj_cell G v i 1 (by decide) i.castSucc (Or.inl rfl)
    have hr := root_adj_cell G v i 1 (by decide) i.succ (Or.inr rfl)
    exact (ih.trans hl.reachable).trans hr.symm.reachable

lemma cell_reachable (v : V) (i : Fin (slots G v)) (a : Fin 3) :
    (graph G).Reachable (first G v) (cell G v i a) := by
  have h := root_reachable G v i.castSucc
  by_cases ha : a = 0
  · subst a
    exact (h.trans (root_adj_cell G v i 1 (by decide) _ (Or.inl rfl)).reachable).trans
      (cell_adj_cell G v i 1 0 (by decide)).reachable
  · exact h.trans (root_adj_cell G v i a ha _ (Or.inl rfl)).reachable

lemma first_reachable {v w : V} (h : G.Reachable v w) :
    (graph G).Reachable (first G v) (first G w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih =>
    have ht := (terminal_adj G h).reachable
    exact (((cell_reachable G _ _ 0).trans ht).trans (cell_reachable G _ _ 0).symm).trans ih

theorem connected (h : G.Connected) : (graph G).Connected := by
  obtain ⟨v⟩ := h.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨first G v,?_⟩
  rintro ⟨w,j | ⟨i,a⟩⟩
  · exact (first_reachable G (h v w)).trans (root_reachable G w j)
  · exact (first_reachable G (h v w)).trans (cell_reachable G w i a)

lemma root_triangle (v : V) (j : Fin (slots G v + 1)) (hne : ∃ w, G.Adj v w) :
    TriangleAt (graph G) (root G v j) := by
  induction j using Fin.induction with
  | zero => exact first_triangle G v hne
  | succ i _ =>
    exact ⟨cell G v i 1,cell G v i 2,
      root_adj_cell G v i 1 (by decide) _ (Or.inr rfl),
      root_adj_cell G v i 2 (by decide) _ (Or.inr rfl),cell_adj_cell G v i 1 2 (by decide)⟩

theorem triangles (hn : ∀ v, ∃ w, G.Adj v w) (x : Vertex G) : TriangleAt (graph G) x := by
  rcases x with ⟨v,j | ⟨i,a⟩⟩
  · exact root_triangle G v j (hn v)
  obtain ⟨b,c,hab,hac,hbc⟩ :=
    (by decide : ∀ a : Fin 3, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c) a
  exact ⟨_,_,cell_adj_cell G v i a b hab,cell_adj_cell G v i a c hac,cell_adj_cell G v i b c hbc⟩

end FracDenom.PortChain

namespace FracDenom.Sectors
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E)

theorem connected : (graph Y).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let a : Vert W C E := (anchor,0)
  have same (t : Tab W C E) (i j : Fin 3) : (graph Y).Reachable (t,i) (t,j) := by
    by_cases h : (t,i) = (t,j)
    · rw [h]
    exact Adj.reachable ((fromRel_adj _ _ _).mpr ⟨h,Or.inl (Or.inl rfl)⟩)
  have rows (w : Wire W E) (b : Bool) (j : Fin 3) :
      (graph Y).Reachable a (row w b,j) := by
    have h : (graph Y).Adj a (row w b,0+2) :=
      (fromRel_adj _ _ _).mpr ⟨by simp [a],Or.inl (Or.inr (Or.inl ⟨w,b,0,rfl,rfl⟩))⟩
    exact h.reachable.trans (same _ _ j)
  refine ⟨a,?_⟩
  rintro ⟨_ | ⟨w,b⟩ | c,j⟩
  · exact same anchor 0 j
  · exact rows w b j
  · have h : (graph Y).Adj (sel c,j)
        (row (Sum.inl (Y.lit c j).1) (!(Y.lit c j).2),0) :=
      (fromRel_adj _ _ _).mpr ⟨by simp,Or.inl (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨c,j,rfl,rfl⟩)))))⟩
    exact (rows _ _ 0).trans h.symm.reachable

theorem graph4_connected : (graph4 Y).Connected := PortChain.connected _ (connected Y)

theorem graph4_triangles (v : PortChain.Vertex (graph Y)) : TriangleAt (graph4 Y) v :=
  PortChain.triangles _ (fun x => ⟨tri x 1,by
    simpa only [tri_zero] using tri_adj Y x 0 1 (by decide)⟩) v

end FracDenom.Sectors

namespace FracDenom.Direct
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sectors.Sys W C E)

theorem connected : (graph Y).Connected := by
  refine (Sectors.connected (base Y)).mono ?_
  intro u v h
  obtain ⟨hne,(h|h)|(h|h)⟩ := (fromRel_adj _ _ _).mp h
  · exact (fromRel_adj _ _ _).mpr ⟨hne,Or.inl (Or.inl h)⟩
  · exact (fromRel_adj _ _ _).mpr ⟨hne,Or.inl (Or.inr (Or.inl h))⟩
  · exact (fromRel_adj _ _ _).mpr ⟨hne,Or.inr (Or.inl h)⟩
  · exact (fromRel_adj _ _ _).mpr ⟨hne,Or.inr (Or.inr (Or.inl h))⟩

theorem graph4_connected : (graph4 Y).Connected := PortChain.connected _ (connected Y)

theorem graph4_triangles (v : PortChain.Vertex (graph Y)) : TriangleAt (graph4 Y) v :=
  PortChain.triangles _ (has_neighbor Y) v

end FracDenom.Direct
