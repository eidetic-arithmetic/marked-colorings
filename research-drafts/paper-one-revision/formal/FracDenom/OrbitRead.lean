/-
Either an ordinary coordinate or the circular coordinate is detected.
-/
import FracDenom.OrbitProduct

open Finset SimpleGraph
open FracDenom.Rings (arc)
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}
variable [DecidableEq I]

theorem Transversal.grid (u : Transversal A) : ArrayWalk (record A) := by
  refine ⟨fun x => u.rich (pivot_maps _ _) (legal u.wide _ _),?_⟩
  intro x k
  cases k with
  | none =>
    let i := focus p (x none)
    have hi := solo (p := p) (x none)
    refine ⟨i,?_⟩
    intro j hj
    rw [record_short,record,trace_mem,sees,extra_mem,hi j hj]
  | some k =>
    have he := ((u.test (pivot_maps p (x none)) (legal u.wide D x) k).steps
      1 (x (some k))).move 0
    rwa [← record_along,← record_along,
      show along (some k) 0 = 0 by funext; simp [along],add_zero] at he

theorem Transversal.detect [Fintype I] (u : Transversal A) :
    (∃ (x : Option I → ℕ) (w : Color p), ∀ i y,
      y ∈ extraRows A (initial p D x) i ↔ w ∈ arc p.m y) ∨
    ∃ (k : I) (x : Option I → ℕ), ∃ e q,
      Chosen (vary A (pivot p (x none)) (initial p D x) k) e q := by
  obtain ⟨k,x,hw⟩ := u.grid.detect u.shift
  cases k with
  | none =>
    simp only [Function.comp_apply,record_short,lengths] at hw
    exact Or.inl ⟨x,(u.rows (legal u.wide D x)).common (r := x none) hw⟩

  | some k =>
    simp only [Function.comp_apply,record_along,lengths] at hw
    exact Or.inr ⟨k,x,(u.test (pivot_maps p _) (legal u.wide D x) k).choose hw⟩

variable {e : Slot p (D k) ≃ Name p (D k)} {q : Color p}

theorem Transversal.extra (u : Transversal A) (hr : Legal R) (r s : ℕ) :
    Chosen (vary A (pivot p r) R k) e q ↔ Chosen (vary A (pivot p s) R k) e q := by
  have hv (z : ℕ) :
      Chosen (vary A (pivot p z) R k) e q ↔ Chosen (vary A (pivot p (z+1)) R k) e q := by
    let j := focus p z
    have hj := solo (p := p) z
    constructor
    · intro hc
      exact hc.stable (u.test (pivot_maps p _) hr _)
        ⟨j,fun i hi _ X => by rw [vary,vary,hj i hi]⟩
    intro hc
    exact hc.stable (u.test (pivot_maps p _) hr _)
      ⟨j,fun i hi _ X => by rw [vary,vary,hj i hi]⟩
  have he (z : ℕ) :
      Chosen (vary A (pivot p 0) R k) e q ↔ Chosen (vary A (pivot p z) R k) e q := by
    induction z with
    | zero => rfl
    | succ z ih => exact ih.trans (hv _)
  exact (he r).symm.trans (he s)

end FracDenom.Orbit
