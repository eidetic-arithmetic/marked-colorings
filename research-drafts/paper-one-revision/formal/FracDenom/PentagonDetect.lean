/-
Rotating each input by one site rotates the trace. Thus the
sum of the individual windings cannot vanish.
-/
import FracDenom.PentagonSeries

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}
variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}

noncomputable def record (A : Tuples D → Prop) (x : I → ℕ) :=
  track (fun i => A (row (initial D x) i))

theorem Transversal.shift (h : Transversal A) (x : I → ℕ) :
    record A (x + fun k => size (D k)) = turn (record A x) := by
  have he (i : Site) :
      row (initial D (x + fun k => size (D k))) i = row (initial D x) (i+1) :=
    funext fun k => panel_shift 1 (x k) i
  unfold record
  simp_rw [he]
  exact (h.good (legal D x)).turn

variable [DecidableEq I]

theorem record_along (A : Tuples D → Prop) (x : I → ℕ) (k : I) (n : ℕ) :
    record A (x + along k n) = long (vary A (initial D x) k) 1 (x k) n := by
  have he : initial D (x+along k n) =
      Function.update (initial D x) k (panel 1 (x k+n)) := by
    funext l
    by_cases hl : l = k
    · subst l; simp [initial,along]
    simp [initial,along,hl,Ne.symm hl]
  unfold record
  rw [he]
  simp_rw [row_edit]
  rfl

theorem Transversal.grid (h : Transversal A) : Grid (record A) := by
  intro x k
  have he := (h.test (legal D x) k).steps 1 (x k) 0
  rw [← record_along,← record_along,
      show along k 0 = 0 by funext; simp [along],add_zero] at he
  exact he

theorem Transversal.detect [Fintype I] (h : Transversal A) :
    ∃ k x e q, Forced (vary A (initial D x) k) e q := by
  obtain ⟨k,x,hw⟩ := circuit h.grid h.shift
  simp_rw [record_along] at hw
  exact ⟨k,x,(h.test (legal D x) k).choose hw⟩

end FracDenom.Pentagon
