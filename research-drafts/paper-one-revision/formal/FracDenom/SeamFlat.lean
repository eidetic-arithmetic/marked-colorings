/-
After projection, a new segment can meet the old drawing only
at a common endpoint. This includes single vertices as pieces.
-/
import FracDenom.SeamScale

open SimpleGraph
namespace FracDenom.Seam
open Theta PlanarEmbed PlanarDeg4Embed
open Ear (Piece)

variable {V : Type} {G : SimpleGraph V} {n : ℕ} {a b x y : V} {e : a ≠ b}
    {f : V → Pt} {g : Face n → Pt} {w : ℝ}

structure Span (g : Face n → Pt) (w : ℝ) : Prop where
  pos : 0 < w
  start : g 0 = (0,0)
  finish : g 1 = (w,0)
  inside : ∀ i, i ≠ 0 → i ≠ 1 → 0 < (g i).1 ∧ (g i).1 < w

theorem Span.range (h : Span g w) (i : Face n) :
    0 ≤ (g i).1/w ∧ (g i).1/w ≤ 1 ∧
    (i ≠ 0 → 0 < (g i).1/w) ∧ (i ≠ 1 → (g i).1/w < 1) := by
  have hp := h.pos
  by_cases h₁ : i = 0
  · simp [h₁,h.start]
  by_cases h₂ : i = 1
  · simp [h₂,h.finish,div_self hp.ne']
  obtain ⟨hl,hu⟩ := h.inside i h₁ h₂
  exact ⟨(div_pos hl hp).le,((div_lt_one hp).mpr hu).le,
    fun _ => div_pos hl hp,fun _ => (div_lt_one hp).mpr hu⟩

theorem touches {p : Pt} (h : IsStraightLineEmbedding (G ⊔ edge a b) f)
    (hne : ¬ G.Adj a b) (hab : a ≠ b) (d : Piece G x y)
    (hp : p ∈ ClosedSeg (f a) (f b)) (hq : p ∈ ClosedSeg (f x) (f y)) :
    (p = f a ∧ (a = x ∨ a = y)) ∨ (p = f b ∧ (b = x ∨ b = y)) := by
  have he : (G ⊔ edge a b).Adj a b :=
    .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hab⟩)
  have at_root {u v : V} (e : (G ⊔ edge a b).Adj u v) (hn : ¬ G.Adj u v)
      (hs : p ∈ ClosedSeg (f u) (f v)) (hh : u = x ∨ u = y) : p = f u := by
    rcases d with hxy | hxy
    · subst y
      have := Ear.singleton hq
      cases hh <;> grind
    by_contra hpu
    rcases hh with rfl|rfl
    · exact hn ((Theta.rays h (.inl hxy) e hq hs hpu) ▸ hxy)
    exact hn ((Theta.rays h (.inl hxy.symm) e (ClosedSeg_symm hq) hs hpu) ▸ hxy.symm)
  by_cases ha : a = x ∨ a = y
  · exact .inl ⟨at_root he hne hp ha,ha⟩
  by_cases hb : b = x ∨ b = y
  · exact .inr ⟨at_root he.symm (fun e => hne e.symm) (ClosedSeg_symm hp) hb,hb⟩
  have hd : Piece (G ⊔ edge a b) x y := d.imp_right Or.inl
  exact (Set.disjoint_left.mp (Ear.pieces h (.inr he) hd
    ⟨fun e => ha (.inl e),fun e => ha (.inr e),fun e => hb (.inl e),fun e => hb (.inr e)⟩)
      hp hq).elim

theorem projection {A B : Pt} (h : Span g w) {i j : Face n} {p : Pt}
    (hp : p ∈ ClosedSeg (squeeze A B w 0 (g i)) (squeeze A B w 0 (g j))) (hne : A ≠ B) :
    p ∈ ClosedSeg A B ∧ (p = A → i = 0 ∨ j = 0) ∧ (p = B → i = 1 ∨ j = 1) := by
  rw [flat,flat] at hp
  obtain ⟨t,ht,hu,rfl⟩ := hp
  rw [Theta.mix]
  obtain ⟨hi,hi',ha,hc⟩ := h.range i
  obtain ⟨hj,hj',hb,hd⟩ := h.range j
  refine ⟨⟨_,by nlinarith,by nlinarith,rfl⟩,?_,?_⟩
  · intro he
    have := Theta.unique hne (he.trans (Theta.start ..).symm)
    by_contra! h'
    specialize ha h'.1
    specialize hb h'.2
    rcases lt_or_eq_of_le ht with h₁|h₁ <;> nlinarith
  · intro he
    have := Theta.unique hne (he.trans (Theta.finish ..).symm)
    by_contra! h'
    specialize hc h'.1
    specialize hd h'.2
    rcases lt_or_eq_of_le ht with h₁|h₁ <;> nlinarith

theorem separate_flat (h : IsStraightLineEmbedding (G ⊔ edge a b) f)
    (hne : ¬ G.Adj a b) (hg : Span g w) (d : Piece G x y) {i j : Face n}
    (ha : Apart (link e n i) (link e n j) (.inl x) (.inl y)) :
    Disjoint (ClosedSeg (squeeze (f a) (f b) w 0 (g i)) (squeeze (f a) (f b) w 0 (g j)))
      (ClosedSeg (f x) (f y)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hs,h₁,h₂⟩ := projection hg hp (h.1.ne e)
  rcases touches h hne e d hs hq with ⟨hu,hv⟩|⟨hu,hv⟩
  · rcases h₁ hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [Apart] at ha
  · rcases h₂ hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [Apart] at ha

end FracDenom.Seam
