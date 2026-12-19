/-
Elementary facts about subdivisions and exposed sides of a polygon.
-/
import FracDenom.ThetaGraph
import FracDenom.PlanarDeg4Embed

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

abbrev Pt := ℝ × ℝ
variable {a b c d q r : Pt} {t u : ℝ}

theorem start (a b : Pt) : segPoint a b 0 = a := by unfold segPoint; simp
theorem finish (a b : Pt) : segPoint a b 1 = b := by unfold segPoint; simp

theorem first (a b : Pt) : a ∈ ClosedSeg a b := ⟨0,le_rfl,zero_le_one,(start ..).symm⟩
theorem last (a b : Pt) : b ∈ ClosedSeg a b := ⟨1,zero_le_one,le_rfl,(finish ..).symm⟩

theorem mix (a b : Pt) (x y z : ℝ) :
    segPoint (segPoint a b x) (segPoint a b y) z = segPoint a b ((1-z)*x+z*y) := by
  unfold segPoint; ext <;> ring

theorem unique (h : a ≠ b) (he : segPoint a b t = segPoint a b u) : t = u := by
  by_contra hn
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [segPoint] at hx hy
  apply h
  ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-u)*(a.1-b.1) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hn))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-u)*(a.2-b.2) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hn))

theorem portion (h : q ∈ ClosedSeg (segPoint a b t) (segPoint a b u)) (hu : t ≤ u) :
    ∃ z, t ≤ z ∧ z ≤ u ∧ q = segPoint a b z := by
  obtain ⟨z,hz,hz',rfl⟩ := h
  exact ⟨_,by nlinarith,by nlinarith,mix ..⟩

theorem near_seg (h : q ∈ ClosedSeg a b) {s : ℝ} (ha : distSq c a ≤ s)
    (hb : distSq c b ≤ s) : distSq c q ≤ s := by
  obtain ⟨z,hz,hz',rfl⟩ := h
  exact (distSq_segPoint_le c a b hz hz').trans (by nlinarith)

theorem move_inside {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ t) (e : segPoint a b s = segPoint a c t) :
    c ∈ ClosedSeg a b := by
  refine ⟨s/t,(div_pos hs ht).le,(div_le_one ht).mpr hs',?_⟩
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  dsimp [segPoint] at hx hy
  unfold segPoint
  ext <;> dsimp <;> field_simp <;> linarith

/-- Distinct rays of old edges cannot meet away from their shared vertex. -/
theorem rays {V : Type} {G : SimpleGraph V} {f : V → Pt} (h : IsStraightLineEmbedding G f)
    {x y z : V} (a : G.Adj x y) (b : G.Adj x z)
    (hp : q ∈ ClosedSeg (f x) (f y)) (hq : q ∈ ClosedSeg (f x) (f z)) (hne : q ≠ f x) :
    y = z := by
  by_contra hn
  obtain ⟨s,hs,_,rfl⟩ := hp
  obtain ⟨t,ht,_,e⟩ := hq
  have hs' : 0 < s := hs.lt_of_ne (fun hz => hne (hz ▸ start ..))
  have ht' : 0 < t := ht.lt_of_ne (fun hz => hne (e.trans (hz ▸ start ..)))
  rcases le_total s t with he|he
  · exact h.2.1 _ _ _ a b.ne.symm (Ne.symm hn)
      (move_inside hs' ht' he e)
  · exact h.2.1 _ _ _ b a.ne.symm hn
      (move_inside ht' hs' he e.symm)

theorem cross_mid (hc : 0 ≤ crossR a b c) (hd : 0 ≤ crossR a b d)
    (hp : 0 < crossR a b c ∨ 0 < crossR a b d) (ht : 0 < t) (ht' : t < 1) :
    0 < crossR a b (segPoint c d t) := by
  rw [crossR_segPoint_linear]
  rcases hp with h|h <;> nlinarith

/-- A segment in one closed half-plane can meet the supporting
line only at its exceptional endpoint, if there is one. -/
theorem exposed (hc : 0 < crossR a b c ∨ c = r) (hd : 0 < crossR a b d ∨ d = r)
    (hr : crossR a b r = 0) (hq : q ∈ ClosedSeg c d) (h : crossR a b q = 0) : q = r := by
  obtain ⟨z,hz,hz',rfl⟩ := hq
  rw [crossR_segPoint_linear] at h
  rcases hc with hc|rfl <;> rcases hd with hd|hd
  · have := le_total (1/2 : ℝ) z
    rcases this with hi|hi <;> exfalso <;> nlinarith
  · rw [hd,hr] at h
    rw [show z = 1 by nlinarith,finish,hd]
  · rw [hr] at h
    rw [show z = 0 by nlinarith,start]
  · rw [hd]; unfold segPoint; ext <;> ring

end FracDenom.Theta
