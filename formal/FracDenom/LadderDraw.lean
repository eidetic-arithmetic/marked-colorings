/-
A straight-line drawing with the four specified corners and no
extra vertex outside the original disk.
-/
import FracDenom.LadderQuad
import FracDenom.LadderGrid

namespace FracDenom.Ladder
open PlanarEmbed PlanarDeg4Embed
open Theta (Pt Quad Port)

noncomputable section

variable {D : ℕ} {x y u v : Pin D} {S : Port → Pt} {q : Pt}

def place (S : Port → Pt) (x : Pin D) := chart S (vert x) (hor x)

theorem aligned (hd : 0 < D) (h : x = y ∨ (block D).Adj x y) :
    vert x = vert y ∨ hor x = hor y := by
  rcases shape hd h with h|h
  · exact .inl (congrArg (grade _) h.1)
  · exact .inr h.2.1

theorem meeting (hd : 0 < D) (h : Quad S) (e : x = y ∨ (block D).Adj x y)
    (f : u = v ∨ (block D).Adj u v)
    (hx : q ∈ ClosedSeg (place S x) (place S y)) (hu : q ∈ ClosedSeg (place S u) (place S v)) :
    Meet x y u v := by
  obtain ⟨s,hs,hs',rfl⟩ := hx
  obtain ⟨t,ht,ht',he⟩ := hu
  unfold place at he
  rw [chart_mix _ (aligned hd e),chart_mix _ (aligned hd f)] at he
  have hx := stays (vert_lo x) (vert_hi hd x) (vert_lo y) (vert_hi hd y) hs hs'
  have hy := stays (hor_lo x) (hor_hi hd x) (hor_lo y) (hor_hi hd y) hs hs'
  have hu := stays (vert_lo u) (vert_hi hd u) (vert_lo v) (vert_hi hd v) ht ht'
  have hv := stays (hor_lo u) (hor_hi hd u) (hor_lo v) (hor_hi hd v) ht ht'
  obtain ⟨hr,hc⟩ := chart_inj h hx.1 hx.2 hy.1 hy.2 hu.1 hu.2 hv.1 hv.2 he
  exact boxes hd e f (overlap hs hs' ht ht' hr) (overlap hs hs' ht ht' hc)

theorem drawing (hd : 0 < D) (h : Quad S) :
    IsStraightLineEmbedding (block D) (place S) := by
  refine ⟨?_,?_,?_⟩
  · intro x y he
    have hh := meeting hd h (x := x) (u := y) (.inl rfl) (.inl rfl) (Theta.first ..)
      (by rw [he]; exact Theta.first ..)
    simpa [Meet] using hh
  · intro x y z e hx hy hz
    have hh := meeting hd h (u := z) (.inr e) (.inl rfl) hz (Theta.first ..)
    simp [Meet,hx.symm,hy.symm] at hh
  · intro x y u v e f a b c d
    apply Set.disjoint_left.mpr
    intro z hx hu
    rcases meeting hd h (.inr e) (.inr f) hx hu with h|h|h|h
    · exact a h
    · exact b h
    · exact c h
    · exact d h

theorem disk (hd : 0 < D) {c : Pt} {ε : ℝ} (hs : ∀ i, distSq c (S i) ≤ ε^2) (x : Pin D) :
    distSq c (place S x) ≤ ε^2 := chart_disk hs (vert_lo x) (vert_hi hd x) (hor_lo x) (hor_hi hd x)

theorem place_corner (hd : 0 < D) (S : Port → Pt) (i : Port) :
    place S (corner D i) = S i := by
  have hs : ((6*D:ℕ) : ℝ) ≠ 0 := by positivity
  have h₁ (j : ℕ) : (span D j : ℝ) ≠ 0 := by exact_mod_cast (span_pos hd j).ne'
  have l (j) (hj : j ≤ 6*D) : place S (left D j) = loRail S (grade (6*D) j) := by
    rw [place,vert,hor,left_row hj,left_col,show grade (span D j) 0 = 0 by simp [grade],chart,Theta.start]
  have r (j) (hj : j ≤ 6*D) : place S (right D j) = hiRail S (grade (6*D) j) := by
    rw [place,vert,hor,right_row hj,right_col hj,show grade (span D j) (span D j) = 1 from
      div_self (h₁ j),chart,Theta.finish]
  have h₀ : grade (6*D) 0 = 0 := by simp [grade]
  have he : grade (6*D) (6*D) = 1 := div_self hs
  fin_cases i
  · change place S (left D 0) = _
    rw [l _ (Nat.zero_le _),h₀,loRail,Theta.start]
    rfl
  · change place S (right D 0) = _
    rw [r _ (Nat.zero_le _),h₀,hiRail,Theta.start]
    rfl
  · change place S (right D (6*D)) = _
    rw [r _ le_rfl,he,hiRail,Theta.finish]
    rfl
  · change place S (left D (6*D)) = _
    rw [l _ le_rfl,he,loRail,Theta.finish]
    rfl

end
end FracDenom.Ladder
