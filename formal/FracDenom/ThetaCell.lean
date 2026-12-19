/-
Proof that the drawn cell is a planar straight-line embedding.
-/
import FracDenom.ThetaQuad

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

abbrev Ends {α : Type} (x y a b : α) := x = a ∧ y = b ∨ x = b ∧ y = a
abbrev Apart {α : Type} (x y a b : α) := x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b

theorem Ends.reverse {α : Type} {x y a b : α} (h : Ends x y a b) : Ends y x a b :=
  h.symm.imp And.symm And.symm

theorem Apart.flip {α : Type} {x y a b : α} (h : Apart x y a b) : Apart a b x y :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

variable {x y u v : Pin} {S : Port → Pt} {r : Pt}

theorem directed {i j : Pin} (h : Ends x y i j) (hp : r ∈ ClosedSeg (place S x) (place S y)) :
    r ∈ ClosedSeg (place S i) (place S j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hp
  · exact ClosedSeg_symm hp

theorem apart_ends {i j : Pin} (h : Apart x y u v) (e : Ends x y i j) : Apart i j u v := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

abbrev Outside (x y : Pin) := ∃ i p q : Port, Ends p q i (i+1) ∧ Ends x y (pin p) (mid i)
abbrev Inside (x y : Pin) := ∃ j : Fin 5, Ends x y (stepPin j.castSucc) (stepPin j.succ)

set_option maxRecDepth 4000 in
theorem shapes (e : block.Adj x y) : Outside x y ∨ Inside x y := by
  apply localize (R := fun u v => Outside u v ∨ Inside u v) _ _ e
  · rintro _ _ (⟨i,p,q,h,a⟩|⟨j,a⟩)
    · exact Or.inl ⟨i,p,q,h,a.reverse⟩
    · exact Or.inr ⟨j,a.reverse⟩
  · decide

set_option maxRecDepth 4000 in
theorem escape (e : block.Adj x y) (hx : u ≠ x) (hy : u ≠ y) :
    ∃ v, block.Adj u v ∧ v ≠ x ∧ v ≠ y := by
  apply localize (R := fun a b => ∀ w, w ≠ a → w ≠ b → ∃ z, block.Adj w z ∧ z ≠ a ∧ z ≠ b)
    _ _ e u hx hy
  · intro a b h w ha hb
    obtain ⟨z,hz,hz',hz''⟩ := h w hb ha
    exact ⟨z,hz,hz'',hz'⟩
  · decide

theorem cell_embedding (h : ∀ x y u v, block.Adj x y → block.Adj u v → Apart x y u v →
    Disjoint (ClosedSeg (place S x) (place S y)) (ClosedSeg (place S u) (place S v))) :
    IsStraightLineEmbedding block (place S) := by
  have third (x y u : Pin) (e : block.Adj x y) (hx : u ≠ x) (hy : u ≠ y) :
      place S u ∉ ClosedSeg (place S x) (place S y) := by
    obtain ⟨v,a,ha,hb⟩ := escape e hx hy
    exact fun hp => Set.disjoint_left.mp (h x y u v e a (Apart.flip ⟨hx,hy,ha,hb⟩)) hp (first ..)
  refine ⟨?_,third,fun x y u v e f a b c d => h x y u v e f ⟨a,b,c,d⟩⟩
  intro x y e
  by_contra hn
  obtain ⟨z,he,hz⟩ := (show ∀ x y, ∃ z, block.Adj x z ∧ z ≠ y by decide) x y
  exact third x z y he (Ne.symm hn) hz.symm (by rw [← e]; exact first ..)

namespace Quad
variable (h : Quad S)
include h

theorem half {i p q : Port} (he : Ends p q i (i+1)) (hr : r ∈ ClosedSeg (S p) (middle S i)) :
    crossR (S i) (S (i+1)) r = 0 ∧ r ≠ S q := by
  obtain ⟨z,hz,hz',rfl⟩ := hr
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : segPoint (S p) (middle S p) z = segPoint (S p) (S (p+1)) (z/2) := by
      unfold middle segPoint; ext <;> ring
    rw [eq]
    refine ⟨crossR_segPoint_self ..,fun e => ?_⟩
    have := unique (h.distinct p) (e.trans (finish ..).symm)
    linarith
  · have eq : segPoint (S (q+1)) (middle S q) z = segPoint (S q) (S (q+1)) (1-z/2) := by
      unfold middle segPoint; ext <;> ring
    rw [eq]
    refine ⟨crossR_segPoint_self ..,fun e => ?_⟩
    have := unique (h.distinct q) (e.trans (start ..).symm)
    linarith

theorem outside (e : Outside x y) (ha : Apart x y u v) :
    Disjoint (ClosedSeg (place S x) (place S y)) (ClosedSeg (place S u) (place S v)) := by
  obtain ⟨i,p,q,he,hh⟩ := e
  have hi := (apart_ends ha hh).flip
  have side_test (z : Pin) (hz : z ≠ pin p) (hm : z ≠ mid i) :
      0 < crossR (S i) (S (i+1)) (place S z) ∨ place S z = S q := by
    by_cases hj : z = pin q
    · exact Or.inr (hj ▸ at_corner S q)
    left
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.strict _ hz hj hm
    · exact h.strict _ hj hz hm
  have hq : crossR (S i) (S (i+1)) (S q) = 0 := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [crossR,mul_comm]
  apply Set.disjoint_left.mpr
  intro r hr hs
  have h' := directed hh hr
  rw [at_corner,at_mid] at h'
  obtain ⟨h₁,h₂⟩ := h.half he h'
  exact h₂ (exposed (side_test _ hi.1 hi.2.1) (side_test _ hi.2.2.1 hi.2.2.2) hq hs h₁)

theorem inside (e : Inside x y) (f : Inside u v) (ha : Apart x y u v) :
    Disjoint (ClosedSeg (place S x) (place S y)) (ClosedSeg (place S u) (place S v)) := by
  obtain ⟨i,he⟩ := e
  obtain ⟨j,hf⟩ := f
  have hi := apart_ends (apart_ends ha he).flip hf
  have hj : j.val+1 < i.val ∨ i.val+1 < j.val := by
    have bound : ∀ i j : Fin 5, Apart (stepPin i.castSucc) (stepPin i.succ)
        (stepPin j.castSucc) (stepPin j.succ) → i.val+1 < j.val ∨ j.val+1 < i.val := by decide
    exact bound j i hi
  apply Set.disjoint_left.mpr
  intro r hr hs
  have h₁ := directed he hr
  have h₂ := directed hf hs
  rw [at_step,at_step,Fin.val_castSucc,Fin.val_succ,chord,chord] at h₁ h₂
  push_cast at h₁ h₂
  obtain ⟨z,hz,hz',eq⟩ := portion h₁ (by linarith)
  obtain ⟨w,hw,hw',eq'⟩ := portion h₂ (by linarith)
  have := unique h.hubs_ne (eq.symm.trans eq')
  rcases hj with ht|ht
  · have : (j.val:ℝ)+1 < i.val := by exact_mod_cast ht
    linarith
  · have : (i.val:ℝ)+1 < j.val := by exact_mod_cast ht
    linarith

theorem embedding : IsStraightLineEmbedding block (place S) := by
  apply cell_embedding
  intro x y u v e f a
  rcases shapes e with b|b
  · exact h.outside b a
  rcases shapes f with c|c
  · exact (h.outside c a.flip).symm
  · exact h.inside b c a

end Quad

end FracDenom.Theta
