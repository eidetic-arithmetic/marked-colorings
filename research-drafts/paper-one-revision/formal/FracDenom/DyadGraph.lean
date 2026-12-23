/-
The graph with its two marked intersections and the edge that
may be drawn through the outer face. Padding retains both readings.
-/
import FracDenom.DyadCorner
import FracDenom.HalfBuild

open SimpleGraph
namespace FracDenom.Dyad
open PlanarEmbed PlanarTileGrid Halves Seam Excess FixedTrim Theta

variable {V U : Type} [Fintype V] [Fintype U] {G : SimpleGraph V}
    {u v w : V} {x a b p k n N : ℕ}

structure Facts (G : SimpleGraph V) (u v w : V) (p k x : ℕ) : Prop where
  first : u ≠ v
  second : u ≠ w
  missing : ¬ G.Adj u v
  plane : IsPlanar (G ⊔ edge u v)
  width : TreewidthLE (G ⊔ edge u v) 3
  degree : DegLE (G ⊔ edge u v) 10
  full : TwoConnected G
  joined : TwoConnected (G ⊔ edge u v)
  fold : HasFold G k p
  one : Forced G u v p k x
  two : Forced G u w p k (k-x)

theorem Facts.map (h : Facts G u v w p k x) (e : V ≃ U) :
    Facts (G.map e.toEmbedding) (e.toEmbedding u) (e.toEmbedding v) (e.toEmbedding w) p k x := by
  classical
  have hm := map_sup_edge G e.toEmbedding h.first
  refine ⟨e.injective.ne h.first,e.injective.ne h.second,?_,?_,?_,?_,h.full.map e,?_,
    (fold_map _).mpr h.fold,?_,?_⟩
  · exact fun g => h.missing (map_adj_apply.mp g)
  · rw [← hm]; exact isPlanar_map _ e.toEmbedding h.plane
  · rw [← hm]; exact width_map h.width e
  · rw [← hm]; exact DegLE.map e.toEmbedding h.degree
  · rw [← hm]; exact h.joined.map e
  · intro q hq L
    exact h.one q hq (L.pull e (fun _ _ g => (map_adj ..).mpr ⟨_,_,g,rfl,rfl⟩))
  intro q hq L
  exact h.two q hq (L.pull e (fun _ _ g => (map_adj ..).mpr ⟨_,_,g,rfl,rfl⟩))

omit [Fintype V] in
theorem along (ht : HasFold G (3*a+b) (8*a+3*b)) (hn : 3 ≤ n) (u v : V) :
    HasFold (Ear.graph G u v n) (3*a+b) (8*a+3*b) := by
  obtain ⟨Ω,i,j,hc,F,hF⟩ := fold_iff.mp ht
  have he : Fintype.card Ω = 2*(3*a+b)+(2*a+b) := by omega
  obtain ⟨R,hR,_⟩ := Halves.extend F hF
    (Halves.free he (by omega) (F u) (F v) (n := n+1) (by omega))
  exact fold_iff.mpr ⟨Ω,i,j,hc,R,hR⟩

theorem pad (hne : u ≠ v) (hne' : u ≠ w) (hm : ¬ G.Adj u v)
    (ho : 3 ≤ Fintype.card V) (hh : Survives G) (hp : IsPlanar (G ⊔ edge u v))
    (hw : TreewidthLE (G ⊔ edge u v) 3) (hd : DegLE (G ⊔ edge u v) 10)
    (hu : deg (G ⊔ edge u v) u ≤ 8) (hv : deg (G ⊔ edge u v) v ≤ 8)
    (ht : HasFold G (3*a+b) (8*a+3*b))
    (hr : Forced G u v (8*a+3*b) (3*a+b) x)
    (hs : Forced G u w (8*a+3*b) (3*a+b) (3*a+b-x)) (hn : 3 ≤ n) :
    Facts (Ear.graph G u v n) (.inl u) (.inl v) (.inl w) (8*a+3*b) (3*a+b) x := by
  have he := (survive_mono hh (show G ≤ G ⊔ edge u v from le_sup_left)).detour ho hne n
  have hc : 3 ≤ Fintype.card (Ear.Vertex V n) := by
    rw [Fintype.card_sum]; exact ho.trans (Nat.le_add_right ..)
  have hj : (G ⊔ edge u v).Adj u v := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩)
  refine ⟨Sum.inl_injective.ne hne,Sum.inl_injective.ne hne',fun g => hm ((Ear.old_iff
    (by omega)).mp g),?_,?_,?_,he.full hc,(survive_mono he le_sup_left).full hc,
    along ht hn u v,?_,?_⟩
  · rw [← Ear.graph_join _ _ _ _ hne]
    exact Ear.plane hp hj (by omega)
  · rw [← Ear.graph_join _ _ _ _ hne]
    exact ear_width hw hj (by decide) n
  · rw [← Ear.graph_join _ _ _ _ hne]
    exact detour_degree (D := 8) hd n hu hv
  · intro q hq L
    exact hr q hq (L.pull Sum.inl (fun _ _ g => (Ear.includeOld G u v n).map_adj g))
  intro q hq L
  exact hs q hq (L.pull Sum.inl (fun _ _ g => (Ear.includeOld G u v n).map_adj g))

theorem build (h : ∀ z, z ≤ 3*a+b → Code a b z n) (hx : x ≤ 3*a+b)
    (hn : 2*n+12 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (u v w : Fin N), Facts G u v w (8*a+3*b) (3*a+b) x := by
  obtain ⟨W,i,H,f,t,ht⟩ := light h (show 3*a+b-x ≤ 3*a+b by omega) starter
    (by decide) (by decide : (0 : Fin 3) ≠ 2)
  obtain ⟨U,j,K,g,s,hs⟩ := light h hx H t.order (f.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have he : x+(3*a+b-x) = 3*a+b := by omega
  obtain ⟨hf,hx',hy'⟩ := corner_numbers t s he
  obtain ⟨h₁,h₂,h₃⟩ := corner_layout t.layout s.layout
  obtain ⟨h₄,h₅⟩ := center (b := b) t.degree s.degree ht hs (by omega)
  obtain ⟨hd,ha,hb⟩ := load t.degree s.degree h₄ h₅
  have h₆ : ¬ K.Adj (g (f 0)) (g (f 1)) := by
    intro h'
    have ha' := t.degree.reflect (s.degree.reflect h')
    simp [starter,edge_adj] at ha'
  have hW := t.cost
  rw [Fintype.card_fin] at hW
  have hU := s.cost
  let m := N-Fintype.card U
  have hc := pad (g.injective.ne (f.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
    (g.injective.ne (f.injective.ne (by decide : (0 : Fin 3) ≠ 2))) h₆ s.order h₁ h₂ h₃
    hd ha hb hf hx' hy' (by unfold m; omega : 3 ≤ m)
  have eq : Fintype.card (Ear.Vertex U m) = N := by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold m; omega
  exact ⟨_,_,_,_,hc.map (Fintype.equivFinOfCardEq eq)⟩

end FracDenom.Dyad
