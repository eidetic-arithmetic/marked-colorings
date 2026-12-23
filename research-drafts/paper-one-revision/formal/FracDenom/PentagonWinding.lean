/-
Closed walks, invariance, and the obstruction supplied by a
single rotation of all positions.
-/
import FracDenom.PentagonTurn

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {i : Site} {f g : ℕ → State} {m n : ℕ}

def winding (f : ℕ → State) (n : ℕ) : ℤ := ∑ t ∈ range n, delta (f t) (f (t+1))

def Steps (f : ℕ → State) := ∀ t, next (f t) (f (t+1))

theorem congruent (f : ℕ → State) (n : ℕ) :
    winding f n % 10 = (code (f n)-code (f 0))%10 := by
  induction n with
  | zero => simp [winding]
  | succ n ih =>
    unfold winding at *
    rw [sum_range_succ,delta]
    omega

theorem rotation (h : f n = turn (f 0)) : winding f n ≠ 0 := by
  have he := congruent f n
  rw [h,shifted] at he
  omega

theorem parallel (s : Steps f) (t : Steps g)
    (h : ∀ j, (diff (f j) (g j)).card ≤ 2) (hf : f n = f 0) (hg : g n = g 0) :
    winding f n = winding g n := by
  have he : winding f n - winding g n =
      ∑ j ∈ range n, (delta (f j) (g j) - delta (f (j+1)) (g (j+1))) := by
    rw [winding,winding,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have := parallel_step (s j) (t j) (h j) (h (j+1))
    omega
  rw [sum_range_sub' (fun j => delta (f j) (g j)),hf,hg,sub_self] at he
  exact sub_eq_zero.mp he

def cut (i : Site) (a : State) : ℤ := (code a - 2*(i.val:ℤ)+1)%10

set_option maxHeartbeats 800000 in
theorem cut_step : ∀ (a b : State) (i : Site), (diff a b).card ≤ 1 →
    (sees a i ↔ sees b i) → delta a b = cut i b - cut i a := by
  decide +kernel

theorem fixed (s : Steps f) (h : ∀ j, sees (f j) i ↔ sees (f 0) i) (e : f n = f 0) :
    winding f n = 0 := by
  have hh (j) : delta (f j) (f (j+1)) = cut i (f (j+1)) - cut i (f j) :=
    cut_step _ _ _ (s j) ((h _).trans (h _).symm)
  unfold winding
  simp_rw [hh]
  rw [sum_range_sub (fun j => cut i (f j)),e,sub_self]

end FracDenom.Pentagon
