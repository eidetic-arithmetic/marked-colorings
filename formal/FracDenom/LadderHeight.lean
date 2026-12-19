/-
Heights assigned on the corners extend to a function changing by
at most one per edge. The projection to row and clipped column
gives a lower bound on distances inside the ladder.
-/
import FracDenom.LadderCycle

open SimpleGraph Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

variable {D : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V}
    {a b u v : V} {i j : Port}

def delta (x y : ℕ) := (x-y)+(y-x)
def coord (x : Pin D) := min x.col (2*D)
def dist (x y : Pin D) := delta x.row y.row + delta (coord x) (coord y)

theorem dist_refl (x : Pin D) : dist x x = 0 := by simp [dist,delta]

theorem coord_left (D i : ℕ) : coord (left D i) = 0 := by simp [coord,left_col]
theorem coord_right {r} (hi : r ≤ 6*D) : coord (right D r) = 2*D := by
  rw [coord,right_col hi,min_eq_right (minimum D r)]

theorem across_corners (D : ℕ) (h : i ≠ j) : 2*D ≤ dist (corner D i) (corner D j) := by
  have hz : 0 ≤ 6*D := Nat.zero_le _
  have hl : 6*D ≤ 6*D := le_rfl
  fin_cases i <;> fin_cases j <;>
    simp [dist,corner,
      left_row hz,left_row hl,right_row hz,right_row hl,coord_left,coord_right hz,coord_right hl,delta] at h ⊢ <;>
      omega

theorem dist_step {x y : Pin D} (h : (block D).Adj x y) (z : Pin D) :
    dist x z ≤ dist y z + 1 := by
  unfold dist delta coord
  rcases h with ⟨a,b⟩|⟨a,⟨b,c⟩|⟨b,c⟩⟩
  · unfold Consec at b; omega
  · unfold Consec at a; omega
  · have := minimum D x.row
    have := minimum D y.row
    unfold Consec at a; omega

open Classical in
noncomputable def value (D : ℕ) (a b u v : V) :=
  if u = a then if v = b then 0 else 2*D
  else if u = b then if v = a then 6*D+2 else 4*D+2
  else if v = a then 2*D+1 else if v = b then 4*D+1 else 3*D+1

theorem nearby (D : ℕ) (a b u v w : V) : value D a b u v ≤ value D a b u w+2*D := by
  unfold value
  split_ifs <;> omega

theorem facing (D : ℕ) (hn : ¬ (u = a ∧ v = b)) : value D a b v u ≤ value D a b u v+1 := by
  unfold value
  split_ifs <;> first | omega | solve_by_elim

variable [Fintype V]

noncomputable def level (G : SimpleGraph V) (t : Slots V) (a b : V) (x : Site D V) :=
  (Girth.nbr G x.1).sup fun v => value D a b x.1 v - dist x.2 (corner D (t x.1 v))

theorem level_point (ht : Assigned G t) (D : ℕ) (a b : V) (e : G.Adj u v) :
    level G t a b (point D t u v) = value D a b u v := by
  unfold level point
  dsimp only
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro w hw
    by_cases h : t u v = t u w
    · rw [ht u v w e (Girth.mem_nbr.mp hw) h]
      exact Nat.sub_le ..
    have := across_corners D h
    have := nearby D a b u w v
    omega
  · have := Finset.le_sup (f := fun w => value D a b u w - dist (corner D (t u v)) (corner D (t u w)))
      (Girth.mem_nbr.mpr e)
    simpa only [dist_refl,Nat.sub_zero] using this

theorem level_row (G : SimpleGraph V) (t : Slots V) (a b : V) {x y : Site D V}
    (h : x.1 = y.1) (he : (block D).Adj x.2 y.2) :
    level G t a b y ≤ level G t a b x+1 := by
  unfold level
  rw [h]
  refine Finset.sup_le ?_
  intro w hw
  have hb := Finset.le_sup (f := fun u => value D a b y.1 u - dist x.2 (corner D (t y.1 u))) hw
  have hh := dist_step he (corner D (t y.1 w))
  omega

end FracDenom.Ladder
