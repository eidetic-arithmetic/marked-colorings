/-
The graph of each order. The auxiliary edge in the inductive
invariant is used for both the drawing and the decomposition.
-/
import FracDenom.HalfPlane
import FracDenom.HalfWidth
import FracDenom.SeamEar
import FracDenom.ThetaStrong
import FracDenom.Strip

open SimpleGraph
namespace FracDenom.Halves
open PlanarEmbed PlanarTileGrid Seam
open Theta (TwoConnected)

variable {V W : Type} {G : SimpleGraph V} {a b : V} {t n k : ℕ}

theorem width_map (h : TreewidthLE G t) (e : V ≃ W) :
    TreewidthLE (G.map e.toEmbedding) t := by
  obtain ⟨D,hD,_⟩ := Bags.lift h e.toEmbedding
  apply Bags.Covers.width (D := D)
  rintro i j (rfl|g)
  · obtain ⟨x,rfl⟩ := e.surjective i
    exact hD (x := x) (.inl rfl)
  obtain ⟨x,y,ha,rfl,rfl⟩ := (map_adj ..).mp g
  exact hD (.inr ha)

theorem fold_map (e : V ≃ W) :
    HasFold (G.map e.toEmbedding) k n ↔ HasFold G k n := by
  constructor
  · rintro ⟨Ω,i,h,⟨F⟩⟩
    exact ⟨Ω,i,h,⟨F.pull e (fun _ _ g => (map_adj ..).mpr ⟨_,_,g,rfl,rfl⟩)⟩⟩
  rintro ⟨Ω,i,h,⟨F⟩⟩
  refine ⟨Ω,i,h,⟨F.pull e.symm ?_⟩⟩
  intro x y g
  obtain ⟨u,v,ha,rfl,rfl⟩ := (map_adj ..).mp g
  simpa using ha

structure Run [Fintype V] (G : SimpleGraph V) (a b : V) (t : ℕ) : Prop where
  size : Fintype.card V = 20*t+6
  frame : Frame G a b
  plane : IsPlanar (G ⊔ edge a b)
  width : TreewidthLE (G ⊔ edge a b) 3
  rows : Rows G a b t

structure Witness [Fintype V] (G : SimpleGraph V) (x y : V) (t : ℕ) : Prop where
  ne : x ≠ y
  missing : ¬ G.Adj x y
  plane : IsPlanar (G ⊔ edge x y)
  width : TreewidthLE (G ⊔ edge x y) 3
  degree : DegLE (G ⊔ edge x y) 9
  full : TwoConnected G
  joined : TwoConnected (G ⊔ edge x y)
  folds : ∀ k n : ℕ, (HasFold G k n ↔ 8*k ≤ 3*n) ∧
    (HasFold (G ⊔ edge x y) k n ↔ num t*k ≤ den t*n)

theorem run (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a b : V), Run G a b t := by
  induction t with
  | zero =>
    exact ⟨Fin 6,inferInstance,opener,0,1,by decide,begin_frame,begin_plane,begin_width,initial⟩
  | succ t ih =>
    obtain ⟨U,i,H,x,y,h⟩ := ih
    refine ⟨_,inferInstance,attach H h.frame.ne,_,_,?_,h.frame.next,advance_plane h.frame h.plane,
      advance_width h.frame.ne h.width,h.rows.next h.frame.ne⟩
    rw [Fintype.card_sum,h.size,Fintype.card_fin]; omega

variable [Fintype V] [Fintype W]

theorem Witness.map (h : Witness G a b t) (e : V ≃ W) :
    Witness (G.map e.toEmbedding) (e.toEmbedding a) (e.toEmbedding b) t := by
  classical
  have hm := map_sup_edge G e.toEmbedding h.ne
  refine ⟨e.injective.ne h.ne,?_,?_,?_,?_,h.full.map e,?_,?_⟩
  · intro g
    obtain ⟨i,j,ha,hi,hj⟩ := (map_adj ..).mp g
    exact h.missing ((e.toEmbedding.injective hi) ▸ (e.toEmbedding.injective hj) ▸ ha)
  all_goals rw [← hm]
  · exact isPlanar_map _ e.toEmbedding h.plane
  · exact width_map h.width e
  · exact DegLE.map e.toEmbedding h.degree
  · exact h.joined.map e
  intro k n
  rw [fold_map,fold_map]
  exact h.folds k n

theorem close (h : Closed G a b) (hm : Matches G a b t) (ht : 0 < t)
    (hp : IsPlanar (G ⊔ edge a b)) (hw : TreewidthLE (G ⊔ edge a b) 3) (hn : 3 ≤ n) :
    Witness (Ear.graph G a b n) (.inl a) (.inl b) t := by
  obtain ⟨hc,hd,hg⟩ := h.pad n
  refine ⟨fun e => h.ne (Sum.inl.inj e),fun e => h.missing ((Ear.old_iff (by omega)).mp e),
    path_plane h hp (by omega),?_,hg,hc,hd,
    (hm.pad ht hn).exact ht (fun e => h.ne (Sum.inl.inj e)) (Ear.joined h.ne G (Nat.zero_le n))⟩
  rw [← Ear.graph_join _ _ _ _ h.ne]
  exact ear_width hw (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,h.ne⟩)) (by decide) n

theorem build {N : ℕ} (ht : 0 < t) (hn : 20*t+14 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (x y : Fin N), Witness G x y t := by
  obtain ⟨U,i,H,a,b,h⟩ := run t
  let m := N-(20*t+11)
  have hc := close h.frame.close (h.rows.cap h.frame.ne) ht (cap_plane h.frame h.plane)
    (cap_width h.frame.ne h.width) (n := m) (by unfold m; omega)
  have hs : Fintype.card (Ear.Vertex (Plus U 5) m) = N := by
    rw [Fintype.card_sum,Fintype.card_sum,h.size,Fintype.card_fin,Fintype.card_fin]
    unfold m; omega
  exact ⟨_,_,_,hc.map (Fintype.equivFinOfCardEq hs)⟩

end FracDenom.Halves
