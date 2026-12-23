/-
Choose an apex away from all old lines. The two new segments
meet each other only there and meet old segments at their roots.
-/
import FracDenom.EarSight

open SimpleGraph
namespace FracDenom.Ear
open Theta PlanarEmbed PlanarDeg4Embed

variable {V : Type} {G : SimpleGraph V} {a b x y : V} {f : V → Pt} {p q : Pt}

structure Apex (G : SimpleGraph V) (f : V → Pt) (a b : V) (q : Pt) : Prop where
  drawing : IsStraightLineEmbedding G f
  distinct : a ≠ b
  left : Clear G f a q
  right : Clear G f b q
  avoids : ∀ x y, x ≠ y → crossR (f x) (f y) q ≠ 0

theorem apex [Fintype V] (h : IsStraightLineEmbedding G f) (e : G.Adj a b) :
    ∃ q, Apex G f a b q := by
  have ha := clear_mid h e
  have hb := clear_mid h e.symm
  rw [mid_sym] at hb
  obtain ⟨r,hr,he⟩ := ha.open_disk
  obtain ⟨s,hs,hf⟩ := hb.open_disk
  obtain ⟨q,hq,hh⟩ := generic h.1 (midpoint (f a) (f b)) (lt_min hr hs)
  exact ⟨q,h,e.ne,he _ (lt_min_iff.mp hq).1,hf _ (lt_min_iff.mp hq).2,hh⟩

theorem transverse {A B C P : Pt} (h : crossR A B C ≠ 0) (h₁ : P ∈ ClosedSeg A B)
    (h₂ : P ∈ ClosedSeg A C) : P = A := by
  obtain ⟨s,_,_,hs⟩ := h₁
  obtain ⟨t,_,_,rfl⟩ := h₂
  have he : crossR A B (segPoint A C t) = 0 := hs ▸ crossR_segPoint_self ..
  rw [crossR_segPoint_linear,show crossR A B A = 0 by simp [crossR],mul_zero,zero_add] at he
  rw [(mul_eq_zero.mp he).resolve_right h,Theta.start]

theorem meets (hc : Clear G f a q) (hn : ∀ x y, x ≠ y → crossR (f x) (f y) q ≠ 0)
    (e : Piece G x y) (h₁ : p ∈ ClosedSeg (f x) (f y)) (h₂ : p ∈ ClosedSeg (f a) q) :
    (x = a ∨ y = a) ∧ p = f a := by
  by_cases hx : x = a
  · subst x
    refine ⟨.inl rfl,?_⟩
    rcases e with rfl|e
    · exact singleton h₁
    · exact transverse (hn _ _ e.ne) h₁ h₂
  by_cases hy : y = a
  · subst y; exact ⟨.inr rfl,transverse (hn _ _ (Ne.symm hx)) (ClosedSeg_symm h₁) h₂⟩
  exact (Set.disjoint_left.mp (hc _ _ hx hy e) h₂ h₁).elim

theorem Apex.ne (h : Apex G f a b q) : f a ≠ q := by
  intro e
  apply h.avoids a b h.distinct
  rw [← e]; simp [crossR]

theorem Apex.join (h : Apex G f a b q) (h₁ : p ∈ ClosedSeg (f a) q)
    (h₂ : p ∈ ClosedSeg q (f b)) : p = q := by
  apply transverse (A := q) (B := f a) (C := f b) _ (ClosedSeg_symm h₁) h₂
  rw [rotate]
  exact h.avoids a b h.distinct

end FracDenom.Ear
