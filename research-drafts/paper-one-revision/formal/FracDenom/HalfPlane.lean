/-
Integer drawings, including the next available segment.
The outer terminals are the unique horizontal extremes.
-/
import FracDenom.HalfFrame
import FracDenom.SeamPlane

open SimpleGraph
namespace FracDenom.Halves
open PlanarEmbed Seam

def startPoints : Fin 6 → ℤ × ℤ :=
  ![(0,0),(12,0),(6,3),(6,9),(6,5),(6,7)]

def cellPoints : Fin 22 → ℤ × ℤ :=
  ![(0,0),(120,0),(60,60),(60,-60),(90,0),(30,0),
    (30,30),(30,-30),(90,30),(90,-30),
    (105,6),(105,-6),(105,2),(105,-2),
    (39,33),(51,27),(43,31),(47,29),
    (39,-33),(51,-27),(43,-31),(47,-29)]

def capPoints : Fin 7 → ℤ × ℤ :=
  ![(0,0),(24,0),(12,0),(6,3),(6,-3),(6,1),(6,-1)]

variable {n : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}

theorem checked {E : List (Fin n × Fin n)} {h : ∀ i, (i,i) ∉ E}
    {i j : Fin n} {p : Fin n → ℤ × ℤ}
    (hc : checkIntEmbedding ((i,j)::E) p = true) :
    IsStraightLineEmbedding (drawing E h ⊔ edge i j) (fun x => intToReal (p x)) := by
  apply isStraightLineEmbedding_of_intCheck _ _ _ hc
  intro x y g
  rcases g with e|e
  · exact Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _) e
  rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem spans {p : Face n → ℤ × ℤ} {w : ℤ} (hw : 0 < w) (ha : p 0 = (0,0))
    (hb : p 1 = (w,0)) (hi : ∀ i, i ≠ 0 → i ≠ 1 → 0 < (p i).1 ∧ (p i).1 < w) :
    Span (fun x => intToReal (p x)) w := by
  refine ⟨by exact_mod_cast hw,by simp [ha,intToReal],by simp [hb,intToReal],?_⟩
  intro i hu hv
  simp only [intToReal]
  exact_mod_cast hi i hu hv

theorem begin_plane : IsPlanar (opener ⊔ edge 0 1) :=
  ⟨_,checked (p := startPoints) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cell_plane :
    IsStraightLineEmbedding (cell ⊔ edge 2 3) (fun x => intToReal (cellPoints x)) :=
  checked (by decide +kernel)

theorem advance_plane (h : Frame G a b) (hp : IsPlanar (G ⊔ edge a b)) :
    IsPlanar (attach G h.ne ⊔ edge (link h.ne 20 2) (link h.ne 20 3)) := by
  rw [attach,← plus_edge _ _ _ (by decide : (2 : Fin 22) ≠ 3)]
  exact Seam.plane hp h.ne h.missing cell_plane
    (spans (w := 120) (by decide) (by rfl) (by rfl) (by decide))

theorem cap_plane (h : Frame G a b) (hp : IsPlanar (G ⊔ edge a b)) :
    IsPlanar (finish G h.ne ⊔ edge (link h.ne 5 2) (link h.ne 5 1)) := by
  rw [finish,← plus_edge _ _ _ (by decide : (2 : Fin 7) ≠ 1)]
  exact Seam.plane hp h.ne h.missing (checked (p := capPoints) (by decide +kernel))
    (spans (w := 24) (by decide) (by rfl) (by rfl) (by decide))

theorem path_plane (h : Closed G a b) (hp : IsPlanar (G ⊔ edge a b)) (hn : 0 < n) :
    IsPlanar (Ear.graph G a b n ⊔ edge (.inl a) (.inl b)) := by
  rw [← Ear.graph_join _ _ _ _ h.ne]
  exact Ear.plane hp (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,h.ne⟩)) hn

end FracDenom.Halves
