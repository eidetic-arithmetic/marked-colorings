/-
Winding lives in one of the palette coordinates. Moving the extra coordinate cannot change its selected letter.
-/
import FracDenom.ClockProduct

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}
variable [DecidableEq I]

theorem Transversal.grid (u : Transversal A) : ArrayWalk (record A) := by
  refine ⟨u.wide,fun x => u.rich (smaller_maps u.wide _) (legal u.wide _ _),?_⟩
  intro x k
  cases k with
  | none =>
    obtain ⟨i,hi⟩ := smaller_step h (x none)
    refine ⟨i,?_⟩
    intro j hj
    rw [record_short,record,trace_mem,sees,extra_mem,hi j hj]
  | some k =>
    have he := ((u.test (smaller_maps u.wide (x none)) (legal u.wide D x) k).steps
      1 (x (some k))).move 0
    rwa [← record_along,← record_along,
      show along (some k) 0 = 0 by funext; simp [along],add_zero] at he

theorem Transversal.detect [Fintype I] (u : Transversal A) :
    ∃ (k : I) (x : Option I → ℕ), ∃ e q,
      Chosen (vary A (smaller h (x none)) (initial h D x) k) e q := by
  obtain ⟨k,x,hw⟩ := u.grid.detect u.shift
  cases k with
  | none =>
    simp only [Function.comp_apply,record_short,lengths] at hw
    exact (hw (no_small_turn u.wide (u.rows (legal u.wide D x)) (x none))).elim
  | some k =>
    simp only [Function.comp_apply,record_along,lengths] at hw
    exact ⟨k,x,(u.test (smaller_maps u.wide _) (legal u.wide D x) k).choose hw⟩

variable {e : Slot h (D k) ≃ Name h (D k)} {q : Color h}

theorem Transversal.extra (u : Transversal A) (hr : Legal R) (r s : ℕ) :
    Chosen (vary A (smaller h r) R k) e q ↔ Chosen (vary A (smaller h s) R k) e q := by
  have hv (z : ℕ) :
      Chosen (vary A (smaller h z) R k) e q ↔ Chosen (vary A (smaller h (z+1)) R k) e q := by
    obtain ⟨j,hj⟩ := smaller_step h z
    constructor
    · intro hc
      exact hc.stable (u.test (smaller_maps u.wide _) hr _)
        ⟨j,fun i hi _ X => by rw [vary,vary,hj i hi]⟩
    intro hc
    exact hc.stable (u.test (smaller_maps u.wide _) hr _)
      ⟨j,fun i hi _ X => by rw [vary,vary,hj i hi]⟩
  have he (z : ℕ) :
      Chosen (vary A (smaller h 0) R k) e q ↔ Chosen (vary A (smaller h z) R k) e q := by
    induction z with
    | zero => rfl
    | succ z ih => exact ih.trans (hv _)
  exact (he r).symm.trans (he s)

end FracDenom.OddPal
