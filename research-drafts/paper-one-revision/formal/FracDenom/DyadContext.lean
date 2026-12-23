/-
An insertion can be used in the presence of any further edges on
the old vertices. These include all pending instructions. Separation
of the three implications also lets us retain just the marked edge
in the drawing and the decomposition.
-/
import FracDenom.DyadPaste

open SimpleGraph
namespace FracDenom.Dyad
open Seam Theta PlanarEmbed

variable {V W U : Type} {n : ℕ}

structure Tile (H : SimpleGraph (Face n)) : Prop where
  pos : 0 < n
  strong : Survives (H ⊔ edge 0 1)
  points : ∃ (g : Face n → Pt) (w : ℝ), IsStraightLineEmbedding (H ⊔ edge 0 1) g ∧ Span g w
  bags : ∃ B, ok 3 [0,1] B ∧ ∀ i j, i = j ∨ H.Adj i j → hits (B++[[0,1]]) i j

structure Carry (G : SimpleGraph V) (H : SimpleGraph W) : Prop where
  strong : Survives G → Survives H
  plane : IsPlanar G → IsPlanar H
  width : TreewidthLE G 3 → TreewidthLE H 3

def Preserve (G : SimpleGraph V) (u v : V) (H : SimpleGraph W) (f : V ↪ W) :=
  ∀ S : SimpleGraph V, Carry (G ⊔ S ⊔ edge u v) (H ⊔ S.map f)

variable {G S : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    {f : V ↪ W} {g : W ↪ U} {u v : V} {a b : W} {T : SimpleGraph (Face n)}

theorem Carry.trans (h : Carry G H) (k : Carry H K) : Carry G K :=
  ⟨k.strong ∘ h.strong,k.plane ∘ h.plane,k.width ∘ h.width⟩

theorem Tile.insert [Fintype V] (t : Tile T) (ho : 3 ≤ Fintype.card V) (e : u ≠ v)
    (S : SimpleGraph V) :
    Carry (G ⊔ S ⊔ edge u v) (graph (G ⊔ S) e T) := by
  obtain ⟨g,w,hg,hw⟩ := t.points
  obtain ⟨B,hB,hh⟩ := t.bags
  exact ⟨fun h => swap_survives h ho e t.strong t.pos,fun h => swap_plane h e hg hw,
    fun h => Seam.width e h hB hh⟩

theorem left_sup (G S : SimpleGraph V) (e : u ≠ v) (T : SimpleGraph (Face n)) :
    graph (G ⊔ S) e T = graph G e T ⊔ S.map (old V n) := by
  ext x y
  constructor
  · intro hx
    rcases choices hx with ⟨p,q,h|h,rfl,rfl⟩|⟨p,q,h,rfl,rfl⟩
    · exact .inl (from_left e T h)
    · exact .inr ((map_adj ..).mpr ⟨p,q,h,rfl,rfl⟩)
    · exact .inl (from_right G e h)
  rintro (hx|hx)
  · rcases choices hx with ⟨p,q,h,rfl,rfl⟩|⟨p,q,h,rfl,rfl⟩
    · exact from_left _ _ (.inl h)
    · exact from_right _ _ h
  obtain ⟨p,q,h,rfl,rfl⟩ := (map_adj ..).mp hx
  exact from_left _ _ (.inr h)

theorem Tile.base [Fintype V] (t : Tile T) (ho : 3 ≤ Fintype.card V) (e : u ≠ v) :
    Preserve G u v (graph G e T) (old V n) := by
  intro S
  rw [← left_sup]
  exact t.insert ho e S

theorem Tile.one [Fintype V] {i j : Face n} (ne : i ≠ j) (t : Tile (T ⊔ edge i j))
    (ho : 3 ≤ Fintype.card V) (e : u ≠ v) {J : SimpleGraph W} {k : Plus V n ↪ W}
    (hp : Preserve (graph G e T) (link e n i) (link e n j) J k) :
    Preserve G u v J ((old V n).trans k) := by
  intro S
  have h := t.insert (G := G) ho e S
  rw [plus_edge _ _ _ ne,left_sup] at h
  have q := h.trans (hp (S.map (old V n)))
  rw [map_map] at q
  exact q

theorem Tile.two [Fintype V] {i j c d : Face n} (ne : i ≠ j) (ne' : c ≠ d)
    (t : Tile (T ⊔ edge c d ⊔ edge i j))
    (ho : 3 ≤ Fintype.card V) (e : u ≠ v) {k : Plus V n ↪ W}
    (hp : Preserve (graph G e T) (link e n i) (link e n j) H k)
    (hp' : Preserve H (k (link e n c)) (k (link e n d)) K g) :
    Preserve G u v K (((old V n).trans k).trans g) := by
  intro S
  have h := t.insert (G := G) ho e S
  rw [plus_edge _ _ _ ne,plus_edge _ _ _ ne',left_sup,sup_assoc (graph G e T)] at h
  have q := h.trans (hp (S.map (old V n) ⊔ edge (link e n c) (link e n d)))
  rw [map_sup_edge _ _ ((link e n).injective.ne ne'),← sup_assoc H] at q
  have z := q.trans (hp' ((S.map (old V n)).map k))
  rw [map_map,map_map] at z
  exact z

end FracDenom.Dyad
