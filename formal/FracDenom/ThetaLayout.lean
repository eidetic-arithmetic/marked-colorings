/-
Clip the old straight edges between the two new ports. A clipped
edge meets a disk only at its own endpoint, and distinct clipped
edges cannot meet, even if the original edges were incident.
-/
import FracDenom.ThetaRadius

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

variable {V : Type} {G : SimpleGraph V} {t : Slots V} {f : V → Pt} {F : Site V → Pt}
    {ε : ℝ} {x y u v : V} {r : Pt}

structure Layout (G : SimpleGraph V) (t : Slots V) (f : V → Pt) (F : Site V → Pt) (ε : ℝ) : Prop where
  old : IsStraightLineEmbedding G f
  safe : Safe G f ε
  cell : ∀ x, IsStraightLineEmbedding block (fun i => F (x,i))
  bound : ∀ x i, distSq (f x) (F (x,i)) ≤ ε^2
  tip : ∀ x y, G.Adj x y → F (point t x y) = circlePt (f x) ε (vecAngle (f y - f x))

def Clip (F : Site V → Pt) (t : Slots V) (x y : V) :=
  ClosedSeg (F (point t x y)) (F (point t y x))

theorem Clip.symm (h : r ∈ Clip F t x y) : r ∈ Clip F t y x := ClosedSeg_symm h

theorem ray_dist (a b : Pt) (z : ℝ) : distSq a (segPoint a b z) = z^2 * distSq a b := by
  unfold distSq segPoint; ring

namespace Layout
variable (h : Layout G t f F ε)
include h

theorem clipped (e : G.Adj x y) (hr : r ∈ Clip F t x y) :
    r ∈ ClosedSeg (f x) (f y) ∧ r ≠ f x ∧
    (distSq (f x) r ≤ ε^2 → r = F (point t x y)) := by
  obtain ⟨s,hs,hs',he⟩ := h.safe.ray e.ne
  obtain ⟨z,hz,hz',hz''⟩ := h.safe.ray e.ne.symm
  have ha := (h.tip x y e).trans he
  have hb : F (point t y x) = segPoint (f x) (f y) (1-z) := by
    rw [h.tip _ _ e.symm,hz'']
    unfold segPoint; ext <;> ring
  unfold Clip at hr
  rw [ha,hb] at hr
  obtain ⟨w,hw,hw',rfl⟩ := portion hr (by linarith)
  have hdist : s^2 * distSq (f x) (f y) = ε^2 := by
    rw [← ray_dist,← he,distSq_circlePt]
  refine ⟨⟨w,by linarith,by linarith,rfl⟩,fun hn => ?_,fun he' => ?_⟩
  · have := unique (h.old.1.ne e.ne) (hn.trans (start ..).symm)
    linarith
  · rw [ray_dist,← hdist] at he'
    have eq := le_of_mul_le_mul_right he' (distSq_pos_of_ne (h.old.1.ne e.ne))
    rw [ha,show w = s by nlinarith]

theorem touches (e : G.Adj x y) (hr : r ∈ Clip F t x y) (hu : distSq (f u) r ≤ ε^2) :
    (u = x ∧ r = F (point t x y)) ∨ (u = y ∧ r = F (point t y x)) := by
  by_cases a : u = x
  · subst u; exact Or.inl ⟨rfl,(h.clipped e hr).2.2 hu⟩
  by_cases b : u = y
  · subst u; exact Or.inr ⟨rfl,(h.clipped e.symm (Clip.symm hr)).2.2 hu⟩
  have := h.safe.far u x y a b (Or.inr e) r (h.clipped e hr).1
  nlinarith [sq_nonneg ε]

theorem separate_clips (e : G.Adj x y) (e' : G.Adj u v) (hr : r ∈ Clip F t x y)
    (hs : r ∈ Clip F t u v) : Ends x y u v := by
  obtain ⟨a,b,_⟩ := h.clipped e hr
  obtain ⟨c,d,_⟩ := h.clipped e' hs
  obtain ⟨a',b',_⟩ := h.clipped e.symm (Clip.symm hr)
  obtain ⟨c',d',_⟩ := h.clipped e'.symm (Clip.symm hs)
  by_cases e₁ : x = u
  · subst u; exact Or.inl ⟨rfl,rays h.old e e' a c b⟩
  by_cases e₂ : x = v
  · subst v; exact Or.inr ⟨rfl,rays h.old e e'.symm a c' b⟩
  by_cases e₃ : y = u
  · subst u; exact Or.inr ⟨rays h.old e.symm e' a' c b',rfl⟩
  by_cases e₄ : y = v
  · subst v; exact Or.inl ⟨rays h.old e.symm e'.symm a' c' b',rfl⟩
  exact (Set.disjoint_left.mp (h.old.2.2 _ _ _ _ e e' e₁ e₂ e₃ e₄) a c).elim

theorem injective : Function.Injective F := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h₁ := h.bound x i
  rw [he] at h₁
  have := h.safe.solo h₁ (h.bound y j)
  subst y
  exact Prod.ext rfl ((h.cell x).1 he)

end Layout

end FracDenom.Theta
