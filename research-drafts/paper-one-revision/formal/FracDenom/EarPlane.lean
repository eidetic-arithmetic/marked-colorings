/-
Straight-line planarity under attachment of a path alongside an edge.
-/
import FracDenom.EarPieces

open SimpleGraph
namespace FracDenom.Ear
open Theta PlanarEmbed PlanarDeg4Embed

variable {V : Type} {G : SimpleGraph V} {a b : V} {f : V → Pt} {q : Pt}
    {n : ℕ} {x y u v : Vertex V n}

namespace Apex
variable (h : Apex G f a b q) (hn : 0 < n)
include h hn

theorem old_leg (e : Original G x y) (d : Leg a b u v) (ha : Apart x y u v) :
    Disjoint (ClosedSeg (plot f a q n x) (plot f a q n y))
      (ClosedSeg (plot f a q n u) (plot f a q n v)) := by
  obtain ⟨x,y,e,rfl,rfl⟩ := e
  obtain ⟨i,j,hi,_,hj,ed⟩ := d
  have hh := apart ha.flip ed
  apply Set.disjoint_left.mpr
  intro p hp hr
  obtain ⟨hs,t,ht,_,he⟩ := leg_range hn hi hj (direct ed hr)
  obtain ⟨hw,hp'⟩ := meets h.left h.avoids e hp hs
  have ht' := Theta.unique h.ne (he.symm.trans (hp'.trans (Theta.start ..).symm))
  have heq : i = 0 := by
    by_contra he'
    have : 0 < (i:ℝ)/n := by have : 0 < i := by omega
                             positivity
    linarith
  rw [heq,start] at hh
  rcases hw with rfl|rfl
  · exact hh.1 rfl
  · exact hh.2.1 rfl

theorem old_end (e : Original G x y) (d : End a b u v) (ha : Apart x y u v) :
    Disjoint (ClosedSeg (plot f a q n x) (plot f a q n y))
      (ClosedSeg (plot f a q n u) (plot f a q n v)) := by
  obtain ⟨x,y,e,rfl,rfl⟩ := e
  have hh := apart ha.flip d
  apply Set.disjoint_left.mpr
  intro p hp hr
  obtain ⟨hw,_⟩ := meets h.right h.avoids e hp (ClosedSeg_symm (end_range hn d hr))
  rcases hw with rfl|rfl
  · exact hh.2.2.1 rfl
  · exact hh.2.2.2 rfl

theorem both_legs (e : Leg a b x y) (d : Leg a b u v) (ha : Apart x y u v) :
    Disjoint (ClosedSeg (plot f a q n x) (plot f a q n y))
      (ClosedSeg (plot f a q n u) (plot f a q n v)) := by
  obtain ⟨i,j,hi,hij,hj,ei⟩ := e
  obtain ⟨k,l,hk,hkl,hl,ek⟩ := d
  have hh := apart (apart ha ei).flip ek
  apply Set.disjoint_left.mpr
  intro p hp hr
  obtain ⟨_,t,ht,ht',he⟩ := leg_range hn hi hj (direct ei hp)
  obtain ⟨_,s,hs,hs',hf⟩ := leg_range hn hk hl (direct ek hr)
  have heq := Theta.unique h.ne (he.symm.trans hf)
  subst s
  have h₁ : k ≤ j := by
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp (hs.trans ht')
  have h₂ : i ≤ l := by
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp (ht.trans hs')
  have h₃ : k ≠ j := fun e => hh.2.1 (congrArg _ e)
  have h₄ : l ≠ i := fun e => hh.2.2.1 (congrArg _ e)
  have h₅ : k ≠ i := fun e => hh.1 (congrArg _ e)
  omega

theorem leg_end (e : Leg a b x y) (d : End a b u v) (ha : Apart x y u v) :
    Disjoint (ClosedSeg (plot f a q n x) (plot f a q n y))
      (ClosedSeg (plot f a q n u) (plot f a q n v)) := by
  obtain ⟨i,j,hi,_,hj,ei⟩ := e
  have hh := apart (apart ha ei).flip d
  apply Set.disjoint_left.mpr
  intro p hp hr
  obtain ⟨hs,t,_,ht,he⟩ := leg_range hn hi hj (direct ei hp)
  have heq := Theta.unique h.ne (he.symm.trans
    ((h.join hs (end_range hn d hr)).trans (Theta.finish ..).symm))
  rw [heq] at ht
  have he' : n ≤ j := by exact_mod_cast (one_le_div (by positivity : (0:ℝ) < n)).mp ht
  exact hh.2.1 (congrArg _ (le_antisymm he' hj))

theorem apart_segments (e : Piece (graph G a b n) x y) (d : Piece (graph G a b n) u v)
    (ha : Apart x y u v) : Disjoint (ClosedSeg (plot f a q n x) (plot f a q n y))
      (ClosedSeg (plot f a q n u) (plot f a q n v)) := by
  rcases classify e with g|g|g <;> rcases classify d with k|k|k
  · obtain ⟨i,j,he,rfl,rfl⟩ := g
    obtain ⟨l,m,hf,rfl,rfl⟩ := k
    exact pieces (G := G) (f := f) (x := i) (y := j) (u := l) (v := m) h.drawing he hf ⟨fun e => ha.1 (congrArg _ e),fun e => ha.2.1 (congrArg _ e),
      fun e => ha.2.2.1 (congrArg _ e),fun e => ha.2.2.2 (congrArg _ e)⟩
  · exact h.old_leg hn g k ha
  · exact h.old_end hn g k ha
  · exact (h.old_leg hn k g ha.flip).symm
  · exact h.both_legs hn g k ha
  · exact h.leg_end hn g k ha
  · exact (h.old_end hn k g ha.flip).symm
  · exact (h.leg_end hn k g ha.flip).symm
  · exact ((apart (apart ha g).flip k).1 rfl).elim

theorem drawing_path : IsStraightLineEmbedding (graph G a b n) (plot f a q n) := by
  refine ⟨?_,?_,fun _ _ _ _ e d r s t w => h.apart_segments hn (.inr e) (.inr d) ⟨r,s,t,w⟩⟩
  · intro x y he
    by_contra hx
    exact Set.disjoint_left.mp (h.apart_segments hn (x := x) (u := y) (.inl rfl) (.inl rfl)
      ⟨hx,hx,hx,hx⟩) (first ..) (by rw [he]; exact first ..)
  · intro x y z e hx hy hz
    exact Set.disjoint_left.mp (h.apart_segments hn (x := z) (.inl rfl) (.inr e)
      ⟨hx,hy,hx,hy⟩) (first ..) hz

end Apex

theorem plane [Fintype V] (hp : IsPlanar G) (e : G.Adj a b) (hn : 0 < n) :
    IsPlanar (graph G a b n) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨q,hq⟩ := apex hf e
  exact ⟨_,hq.drawing_path hn⟩

end FracDenom.Ear
