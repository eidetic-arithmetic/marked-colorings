/-
One coordinate of a rotating product of frames has a circuit of nonzero winding.
-/
import FracDenom.OrbitCircuit
import FracDenom.OrbitVisits

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

variable {I : Type} [DecidableEq I] {X : (I → ℕ) → Finset (Site p)}
    {x N : I → ℕ}

structure ArrayWalk (X : (I → ℕ) → Finset (Site p)) : Prop where
  rich : ∀ x, Rich (X x)
  move : ∀ x i, ∃ j, AtMost j (X x) (X (x+along i 1))

theorem ArrayWalk.stuck (u : ArrayWalk X) (w : List I) (hx : ¬ Fits (X x)) :
    X (x+endAt w) = X x := by
  induction w generalizing x with
  | nil => simp [show endAt ([]:List I) = 0 by funext; simp [endAt]]
  | cons i w ih =>
    have hh : X (x+along i 1) = X x := by
      by_contra hn
      exact hx (((u.move x i).choose_spec.apart p.rank
        (u.rich _) (u.rich _) (Ne.symm hn)).2.1)
    rw [end_cons,← add_assoc,ih (by rw [hh]; exact hx),hh]

set_option maxHeartbeats 650000 in
theorem ArrayWalk.detect [Fintype I] (u : ArrayWalk X)
    (hr : ∀ x j, j ∈ X (x+N) ↔ j+1 ∈ X x) :
    ∃ (i : I) (x : I → ℕ), wind (fun z => (read ∘ X) (x+along i z)) (p.q * N i) ≠ 0 := by
  have hv := p.rank
  have hh (x : I → ℕ) : Fits (X x) := by
    by_contra hn
    have hu := u.stuck (blocks N univ.toList) hn
    rw [complete] at hu
    apply no_repeat hv (u.rich x)
    intro j
    simpa only [hu] using hr x j
  have hg : Grid (read ∘ X) :=
    ⟨fun x i => (u.move x i).choose_spec.one hv (u.rich _) (u.rich _)⟩
  exact circuit (F := read ∘ X) hg (N := N) (fun x => slide hv (hh x) (hh (x+N)) (hr x))

end FracDenom.Orbit
