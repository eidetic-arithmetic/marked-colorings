/-
The complete cone and every spanning subgraph admit a single
drawing away from the apex.
-/
import FracDenom.RoadPlane
import FracDenom.SpokeGraph

open SimpleGraph
namespace FracDenom.Spokes
open PlanarEmbed PlanarTileGrid

variable {V W : Type} {G H : SimpleGraph V} {o x y : V} {m b n : ℕ}

def Off (G : SimpleGraph V) (o : V) :=
  ∃ H : SimpleGraph V, IsPlanar H ∧ ∀ x y, x ≠ o → y ≠ o → G.Adj x y → H.Adj x y

theorem Off.plane (h : Off G o) : IsPlanar (G.induce {v | v ≠ o}) := by
  obtain ⟨H,hp,he⟩ := h
  exact Roads.plane_of_injection hp Subtype.val Subtype.val_injective
    (fun i j e => he _ _ i.property j.property e)

theorem Off.mono (h : Off H o) (he : G ≤ H) : Off G o := by
  obtain ⟨K,hp,hk⟩ := h
  exact ⟨K,hp,fun x y hx hy e => hk x y hx hy (he e)⟩

variable [Fintype V]

theorem Off.ear (h : Off G o) (e : G.Adj x y) (hx : x ≠ o) (hy : y ≠ o) (hn : 0 < n) :
    Off (Ear.graph G x y n) (.inl o) := by
  obtain ⟨H,hp,he⟩ := h
  refine ⟨_,Ear.plane hp (he _ _ hx hy e) hn,?_⟩
  intro i j hi hj hij
  rcases hij with h|h
  · obtain ⟨u,v,hu,rfl,rfl⟩ := (map_adj ..).mp h
    exact (Ear.includeOld _ _ _ _).map_adj (he u v (fun h => hi (by rw [h];rfl))
      (fun h => hj (by rw [h];rfl)) hu)
  exact Or.inr h

theorem planar [Fintype G.edgeSet] [Nontrivial V] (hp : IsPlanar G) (hc : G.Connected)
    (hm : 0 < m) (hb : 0 < b) : Off (graph G m b) hub := by
  classical
  let f : V ↪ Option V := ⟨some,Option.some_injective _⟩
  have hh := isPlanar_map G f hp
  refine (roads G m b).planar_off hh ?_ (z := none) ?_
  · rintro (v|e)
    · change 0 < 2*m-1;omega
    change 0 < 2*b;omega
  rintro (v|e)
  · obtain ⟨u,hu⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact ⟨some u,(map_adj ..).mpr ⟨v,u,hu,rfl,rfl⟩,fun h => (h rfl).elim⟩
  exact ⟨some (Stretch.right e),(map_adj ..).mpr ⟨_,_,Stretch.edge e,rfl,rfl⟩,fun _ => rfl⟩

end FracDenom.Spokes
