/-
An exchange keeping the minimum carries the same marked letters.
-/
import FracDenom.WitnessTriple

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


noncomputable def marks (W : Frame X I → ℕ) (f : Frame X I) (x : X) :=
  (tag W f {x}).map (f x)

omit [Fintype I] in
theorem marked (W : Frame X I → ℕ) (f : Frame X I) (x : X) (u : I) :
    marks W f x = some u ↔ tag W f {x} = some ((f x).symm u) := by
  unfold marks
  cases tag W f {x} <;> simp [Equiv.eq_symm_apply]

theorem Low.stamp (p : Low L W m f) (q : Low L W m (flip f S i j)) :
    marks W (flip f S i j) = marks W f := by
  funext a
  unfold marks
  by_cases ha : a ∈ S
  · rw [p.inside q (singleton_subset_iff.mpr ha)]
    cases tag W f {a} <;> simp [flip,turn_apply,ha]
  rw [p.away q (disjoint_singleton_right.mpr ha)]
  simp [flip,turn,ha]

variable [Fintype X]

theorem Low.one (p : Low L W m f) (q : Low L W m (flip f {x} i j)) :
    tag W (flip f {x} i j) = tag W f := by
  funext A
  by_cases h : x ∈ A
  · rw [← q.compl A,← p.compl A]
    exact p.away q (disjoint_singleton_left.mpr (by simp [h]))
  exact p.away q (disjoint_singleton_left.mpr h)

end FracDenom.Witness
