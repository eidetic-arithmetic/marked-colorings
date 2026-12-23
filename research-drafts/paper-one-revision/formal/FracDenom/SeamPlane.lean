/-
A straight-line insertion theorem. The original graph has an
available straight segment. The piece to be inserted has unique
horizontal extremes at the prescribed pair.
-/
import FracDenom.SeamFlat

open SimpleGraph
namespace FracDenom.Seam
open Theta PlanarEmbed PlanarDeg4Embed PlanarCrossoverGeom
open Ear (Piece)

variable {V : Type} {G : SimpleGraph V} {n : ℕ} {a b x y : V} {e : a ≠ b}
    {H : SimpleGraph (Face n)} {f : V → Pt} {g : Face n → Pt} {w : ℝ}

def Clear (G : SimpleGraph V) (e : a ≠ b) (f : V → Pt) (g : Face n → Pt) :=
  ∀ i j x y, Piece G x y → Apart (link e n i) (link e n j) (.inl x) (.inl y) →
    Disjoint (ClosedSeg (g i) (g j)) (ClosedSeg (f x) (f y))

theorem make_clear [Fintype V] (h : IsStraightLineEmbedding (G ⊔ edge a b) f)
    (hne : ¬ G.Adj a b) (hg : Span g w) (e : a ≠ b) :
    ∃ r : ℝ, 0 < r ∧ Clear G e f (fun i => squeeze (f a) (f b) w r (g i)) := by
  classical
  let P := {z : (Face n × Face n) × V × V // Piece G z.2.1 z.2.2 ∧
    Apart (link e n z.1.1) (link e n z.1.2) (.inl z.2.1) (.inl z.2.2)}
  choose d hd he using fun i : P =>
    exists_distSq_pos_segs (separate_flat h hne hg i.2.1 i.2.2)
  obtain ⟨δ,hδ,hu⟩ := PlanarCrossoverEmbed.exists_pos_lt_all d hd
  obtain ⟨r,hr,hf⟩ := small (f a) (f b) w g hδ
  refine ⟨r,hr,fun i j x y hp ha => Set.disjoint_left.mpr ?_⟩
  rintro q ⟨t,ht,ht',rfl⟩ hq
  let z : P := ⟨((i,j),x,y),hp,ha⟩
  have hh := he z _ (show segPoint (squeeze (f a) (f b) w 0 (g i))
      (squeeze (f a) (f b) w 0 (g j)) t ∈ _ from ⟨t,ht,ht',rfl⟩) _ hq
  exact (hu z).not_ge (hh.trans (close_segments (hf i) (hf j) ht ht').le)

theorem sources {p q : Plus V n} (h : Piece (graph G e H) p q) :
    (∃ x y, Piece G x y ∧ Sum.inl x = p ∧ Sum.inl y = q) ∨
    (∃ i j, Piece H i j ∧ link e n i = p ∧ link e n j = q) := by
  rcases h with rfl|h
  · cases p with
    | inl x => exact .inl ⟨x,x,.inl rfl,rfl,rfl⟩
    | inr i => exact .inr ⟨index i,index i,.inl rfl,rfl,rfl⟩
  rcases choices h with ⟨x,y,g,hx,hy⟩|⟨i,j,g,hi,hj⟩
  · exact .inl ⟨x,y,.inr g,hx,hy⟩
  · exact .inr ⟨i,j,.inr g,hi,hj⟩

theorem draw (hf : IsStraightLineEmbedding G f) (hg : IsStraightLineEmbedding H g)
    (ha : f a = g 0) (hb : f b = g 1) (hc : Clear G e f g) :
    IsStraightLineEmbedding (graph G e H) (paste f g) := by
  have hp := paste_right e ha hb
  have aux {p q u v : Plus V n} (hd : Piece (graph G e H) p q)
      (he : Piece (graph G e H) u v) (h : Apart p q u v) :
      Disjoint (ClosedSeg (paste f g p) (paste f g q)) (ClosedSeg (paste f g u) (paste f g v)) := by
    rcases sources hd with ⟨x,y,j,rfl,rfl⟩|⟨x,y,j,rfl,rfl⟩ <;>
      rcases sources he with ⟨c,d,k,rfl,rfl⟩|⟨c,d,k,rfl,rfl⟩
    · simp only [paste_left]
      exact Ear.pieces hf j k (by simpa [Apart] using h)
    · rw [hp,hp]; exact (hc c d x y j h.flip).symm
    · rw [hp,hp]; exact hc x y c d k h
    · rw [hp,hp,hp,hp]
      exact Ear.pieces hg j k (by simpa [Apart] using h)
  refine ⟨?_,?_,fun _ _ _ _ j k g₁ g₂ g₃ g₄ => aux (.inr j) (.inr k) ⟨g₁,g₂,g₃,g₄⟩⟩
  · intro i j he
    by_contra h
    exact Set.disjoint_left.mp (aux (p := i) (u := j) (.inl rfl) (.inl rfl) ⟨h,h,h,h⟩)
      (first ..) (by rw [he]; exact first ..)
  intro i j k h h₁ h₂ he
  exact Set.disjoint_left.mp (aux (p := k) (.inl rfl) (.inr h) ⟨h₁,h₂,h₁,h₂⟩) (first ..) he

theorem plane [Fintype V] (h : IsPlanar (G ⊔ edge a b)) (e : a ≠ b) (hne : ¬ G.Adj a b)
    (hg : IsStraightLineEmbedding H g) (hw : Span g w) :
    IsPlanar (graph G e H) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨r,hr,hc⟩ := make_clear hf hne hw e
  have h₁ : IsStraightLineEmbedding G f :=
    ⟨hf.1,fun i j k g => hf.2.1 i j k (.inl g),
      fun i j k l g t => hf.2.2 i j k l (.inl g) (.inl t)⟩
  have h₂ := preserve hg (hf.1.ne e) hw.pos hr
  exact ⟨_,draw h₁ h₂ (by rw [hw.start,Seam.start]) (by rw [hw.finish,Seam.finish _ _ _ hw.pos]) hc⟩

end FracDenom.Seam
