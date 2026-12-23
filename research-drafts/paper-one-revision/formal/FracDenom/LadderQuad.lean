/-
Bilinear coordinates in a strictly convex quadrilateral. Lines of
constant first coordinate are disjoint chords. Their endpoints
subdivide the two opposite sides in the prescribed order.
-/
import FracDenom.ThetaQuad

namespace FracDenom.Ladder
open PlanarEmbed PlanarDeg4Embed
open Theta (Pt Quad Port)

noncomputable section

def loRail (S : Port → Pt) (u : ℝ) := segPoint (S 0) (S 3) u
def hiRail (S : Port → Pt) (u : ℝ) := segPoint (S 1) (S 2) u
def chart (S : Port → Pt) (u v : ℝ) := segPoint (loRail S u) (hiRail S u) v

variable {u v w z a b : ℝ} {S : Port → Pt}

theorem positive_mix (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 < (1-u)*a+u*b := by
  rcases lt_or_eq_of_le hu with h|h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu') ha.le) (mul_pos h hb)
  · rw [← h]; simpa

theorem left_area (S : Port → Pt) (u w : ℝ) :
    crossR (loRail S u) (hiRail S u) (loRail S w) =
      (w-u)*((1-u)*crossR (S 0) (S 1) (S 3)+u*crossR (S 2) (S 3) (S 0)) := by
  unfold loRail hiRail crossR segPoint
  ring

theorem right_area (S : Port → Pt) (u w : ℝ) :
    crossR (loRail S u) (hiRail S u) (hiRail S w) =
      (w-u)*((1-u)*crossR (S 0) (S 1) (S 2)+u*crossR (S 1) (S 2) (S 3)) := by
  unfold loRail hiRail crossR segPoint
  ring

variable (h : Quad S)
include h

theorem side_positive (hu : 0 ≤ u) (hu' : u ≤ 1) (hw : u < w) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 < crossR (loRail S u) (hiRail S u) (chart S w z) := by
  rw [chart,crossR_segPoint_linear,left_area,right_area]
  exact positive_mix (mul_pos (sub_pos.mpr hw)
    (positive_mix (h 0 3 (by decide) (by decide)) (h 2 0 (by decide) (by decide)) hu hu'))
    (mul_pos (sub_pos.mpr hw)
    (positive_mix (h 0 2 (by decide) (by decide)) (h 1 3 (by decide) (by decide)) hu hu')) hz hz'

theorem rails_ne (hu : 0 ≤ u) (hu' : u ≤ 1) : loRail S u ≠ hiRail S u := by
  intro e
  have hh := side_positive h hu hu' (lt_add_one u) le_rfl zero_le_one
  rw [e] at hh
  simp [crossR] at hh

theorem chart_inj (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (e : chart S u v = chart S w z) : u = w ∧ v = z := by
  rcases lt_trichotomy u w with ha|rfl|ha
  · have hh := side_positive h hu hu' ha hz hz'
    rw [← e,chart,crossR_segPoint_self] at hh
    exact (lt_irrefl _ hh).elim
  · exact ⟨rfl,Theta.unique (rails_ne h hu hu') e⟩
  · have hh := side_positive h hw hw' ha hv hv'
    rw [e,chart,crossR_segPoint_self] at hh
    exact (lt_irrefl _ hh).elim

omit h in
theorem chart_mix (S : Port → Pt) (e : u = w ∨ v = z) (t : ℝ) :
    segPoint (chart S u v) (chart S w z) t =
      chart S ((1-t)*u+t*w) ((1-t)*v+t*z) := by
  rcases e with rfl|rfl <;> unfold chart loRail hiRail segPoint <;> ext <;> ring

omit h in
theorem chart_disk {c : Pt} {ε : ℝ} (hs : ∀ i, distSq c (S i) ≤ ε^2)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    distSq c (chart S u v) ≤ ε^2 :=
  Theta.near_seg (show chart S u v ∈ ClosedSeg (loRail S u) (hiRail S u) from ⟨v,hv,hv',rfl⟩)
    (Theta.near_seg ⟨u,hu,hu',rfl⟩ (hs 0) (hs 3)) (Theta.near_seg ⟨u,hu,hu',rfl⟩ (hs 1) (hs 2))

end
end FracDenom.Ladder
