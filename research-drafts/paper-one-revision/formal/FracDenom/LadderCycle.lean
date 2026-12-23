/-
Cut a rung at column j. A height function changes by one along
both rails and by at most one on every uncut rung. On the cut
edge its jump is at least 4D+3.
-/
import FracDenom.LadderDetour

open SimpleGraph
namespace FracDenom.Ladder

variable {D i j : ℕ} {x y : Pin D}

def margin (i : ℕ) := if i%2 = 0 then 2 else 1
def shift (i r : ℕ) := min (margin i) ((i-r)+(r-i))
def gap (D i : ℕ) := 2*D+2*margin i

theorem side_space (hd : 0 < D) {r : ℕ} (h : r ≠ i) :
    gap D i ≤ span D r+2*shift i r := by
  unfold shift gap margin span
  split_ifs <;> omega

theorem clearance (hd : 0 < D) (i : ℕ) :
    4*D+4 ≤ span D i+gap D i := by
  unfold span gap margin
  split_ifs <;> omega

def climb (i j : ℕ) (p : Pin D) :=
  if p.row = i then
    if p.col ≤ j then j-p.col else j+gap D i+span D i-p.col
  else min (j+shift i p.row+p.col) (j+gap D i-shift i p.row)

theorem climb_left (h : x.col = 0) (i j : ℕ) : climb i j x = j+shift i x.row := by
  unfold climb
  rw [h]
  unfold shift gap
  split_ifs <;> omega

theorem climb_right (hd : 0 < D) (hj : j < span D i) (h : x.col = span D x.row) :
    climb i j x = j+gap D i-shift i x.row := by
  unfold climb
  rw [h]
  split_ifs with hx hc
  · rw [hx] at hc; omega
  · rw [hx]
    unfold shift
    omega
  · have := side_space (D := D) hd hx
    omega

theorem shift_step (i : ℕ) {a b : ℕ} (h : Consec a b) :
    shift i a ≤ shift i b+1 := by
  unfold Consec at h
  unfold shift
  omega

theorem climb_rail (hd : 0 < D) (hj : j < span D i) (e : (rails D).Adj x y) :
    climb i j y ≤ climb i j x+1 := by
  rcases e.2 with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [climb_left hx,climb_left hy]
    have := shift_step i e.symm.1
    omega
  · rw [climb_right hd hj hx,climb_right hd hj hy]
    have := shift_step i e.1
    omega

theorem climb_step (hd : 0 < D) (hr : x.row = y.row) (hc : x.col+1 = y.col)
    (p q : Pin D) (e : (block D).Adj p q) (h : s(x,y) ≠ s(p,q)) :
    climb x.row x.col q ≤ climb x.row x.col p + 1 := by
  have hj : x.col < span D x.row := by rw [hr]; have := y.hc; omega
  rcases e with ⟨he,ha⟩|he
  · unfold Consec at ha
    unfold climb
    rw [he]
    split_ifs with hs hp hq
    all_goals try omega
    exfalso
    exact h (by rw [show p = x from Pin.ext (by omega) (by omega),
      show q = y from Pin.ext (by omega) (by omega)])
  · exact climb_rail hd hj he

theorem rung_detour (hd : 0 < D) (hr : x.row = y.row) (hc : x.col+1 = y.col)
    (w : (block D).Walk x y) (hw : s(x,y) ∉ w.edges) : 4*D+3 ≤ w.length := by
  have he := Theta.distance_bound (climb_step hd hr hc) w hw
  unfold climb at he
  rw [← hr] at he
  have := clearance hd x.row
  split_ifs at he <;> omega

theorem block_girth (hd : 0 < D) : ((4*D+4:ℕ) : ℕ∞) ≤ (block D).egirth := by
  apply protect (g := 4*D+3) (rails_wide hd _)
  intro x y e he w hw
  obtain ⟨hr,h|h⟩ := (show _ ∨ _ from e).resolve_right he
  · exact rung_detour hd hr h w hw
  have hh := rung_detour hd hr.symm h w.reverse
    (by rw [Walk.edges_reverse,List.mem_reverse,Sym2.eq_swap]; exact hw)
  rwa [Walk.length_reverse] at hh

end FracDenom.Ladder
