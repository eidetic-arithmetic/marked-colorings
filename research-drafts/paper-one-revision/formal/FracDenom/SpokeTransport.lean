/-
Renumber the two settings simultaneously and read off the
shortest odd cycle and the ordinary girth in each.
-/
import FracDenom.SpokeOutput

open SimpleGraph
namespace FracDenom.Spokes
open PlanarEmbed PlanarTileGrid

variable {V W : Type} {G : SimpleGraph V} {o x y : V} {h D : ℕ} {R : ℝ}

theorem Off.map [Fintype V] [Fintype W] (hp : Off G o) (f : V ↪ W) : Off (G.map f) (f o) := by
  classical
  obtain ⟨H,hh,he⟩ := hp
  refine ⟨H.map f,isPlanar_map H f hh,?_⟩
  intro a b ha hb e
  obtain ⟨i,j,hij,rfl,rfl⟩ := (map_adj ..).mp e
  exact (map_adj ..).mpr ⟨_,_,he i j (mt (congrArg f) ha) (mt (congrArg f) hb) hij,rfl,rfl⟩

theorem Away.map [Finite V] [Finite W] (hd : Away G o D) (f : V ≃ W) :
    Away (G.map f.toEmbedding) (f o) D := by
  intro w hw
  obtain ⟨i,rfl⟩ := f.surjective w
  have hs : (G.map f.toEmbedding).neighborSet (f i) ⊆ f '' G.neighborSet i := by
    intro j hj
    obtain ⟨u,v,he,hu,hv⟩ := (map_adj ..).mp hj
    exact ⟨v,(f.injective hu) ▸ he,hv⟩
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Set.toFinite _)).trans
    (hd _ (mt (congrArg f) hw)))

variable [Fintype V] [DecidableEq V]

theorem Output.map [Fintype W] [DecidableEq W] (z : Output h G o x y R) (f : V ≃ W) :
    Output h (G.map f.toEmbedding) (f o) (f x) (f y) R := by
  let _ : Nonempty V := ⟨o⟩
  have hm : (G ⊔ edge x y).map f.toEmbedding = G.map f.toEmbedding ⊔ edge (f x) (f y) :=
    map_sup_edge _ _ z.ne
  have hr := Ladder.renumber (G ⊔ edge x y) f
  obtain ⟨i,_⟩ := (Ladder.renumber G f).maps
  refine ⟨f.injective.ne z.ne,?_,?_,?_,?_,walk_map i z.loop,z.first.map f,?_,
    (Ladder.renumber G f).chi.trans z.before,?_,?_⟩
  · intro ha
    obtain ⟨u,v,hg,h₁,h₂⟩ := (SimpleGraph.map_adj _ _ _ _).mp ha
    exact z.missing ((f.injective h₁) ▸ (f.injective h₂) ▸ hg)
  all_goals rw [← hm]
  · exact z.off.map _
  · exact z.degree.map _
  · exact Paste.wide_map z.wide _
  · exact z.second.map f
  · rw [hr.chi];exact z.rises
  rw [hr.chi];exact z.small

theorem Output.cycles (z : Output h G o x y R) :
    G.egirth = ↑(6*h+1:ℕ) ∧ Two.First G (3*h) ∧
    (G ⊔ edge x y).egirth = ↑(6*h+1:ℕ) ∧ Two.First (G ⊔ edge x y) (3*h) := by
  let _ : Nonempty V := ⟨o⟩
  have hl : Two.Loop (G ⊔ edge x y) (3*h) := walk_map ⟨id,fun e => Or.inl e⟩ z.loop
  rw [show 6*h+1 = 2*(3*h)+1 by ring]
  have hg : ((2*(3*h)+1:ℕ):ℕ∞) ≤ (G ⊔ edge x y).egirth := by
    rw [show 2*(3*h)+1 = 6*h+1 by ring];exact z.wide
  obtain ⟨ha,hb⟩ := exact_cycle z.loop (show ((2*(3*h)+1:ℕ):ℕ∞) ≤ G.egirth from by
    apply le_egirth.mpr
    intro v w hw
    have := le_egirth.mp hg v _ (hw.mapLe (le_sup_left (b := edge x y)))
    simpa using this)
  exact ⟨ha,hb,exact_cycle hl hg⟩

end FracDenom.Spokes
