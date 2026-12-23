/-
Nearly full independent sets on products. Fix all but one coordinate to read a test, with the shorter cycle held fixed.
-/
import FracDenom.ClockTravel

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}

abbrev Tuples {I : Type} (h : ℕ) (D : I → ℕ) := ∀ k, ListAt h (D k)
abbrev Series {I : Type} (h : ℕ) (D : I → ℕ) := ∀ k, Site h → ListAt h (D k)
abbrev Extra (h : ℕ) := Site (h-2)

def row (R : Series h D) (i : Site h) : Tuples h D := fun k => R k i
def Legal (R : Series h D) := ∀ k, Proper (R k)
def Apart (X Y : Tuples h D) := ∀ k, Disjoint (X k).val (Y k).val

noncomputable def traceOf (A : Extra h → Tuples h D → Prop) (C : Site h → Extra h)
    (R : Series h D) := track fun i => A (C i) (row R i)

structure Transversal (A : Extra h → Tuples h D → Prop) : Prop where
  wide : 3 ≤ h
  blocked : ∀ ⦃x y X Y⦄, Near x y → Apart X Y → A x X → ¬A y Y
  many : ∀ ⦃C R⦄, Maps C → Legal R → h ≤ (traceOf A C R).card + 1

variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}

theorem trace_mem : i ∈ traceOf A C R ↔ A (C i) (row R i) := mem_track

theorem Transversal.rich (u : Transversal A) (hc : Maps C) (hr : Legal R) :
    Rich (traceOf A C R) := by
  refine ⟨?_,u.many hc hr⟩
  intro i hi hj
  exact u.blocked (hc i) (fun k => hr k i) (trace_mem.mp hi) (trace_mem.mp hj)

variable [DecidableEq I]

def vary (A : Extra h → Tuples h D → Prop) (C : Site h → Extra h)
    (R : Series h D) (k : I) (i : Site h) (X : ListAt h (D k)) :=
  A (C i) (Function.update (row R i) k X)

theorem Legal.edit (v : Legal R) {B : Site h → ListAt h (D k)} (hb : Proper B) :
    Legal (Function.update R k B) := by
  intro l
  by_cases hl : l = k
  · subst l; rwa [Function.update_self]
  rw [Function.update_of_ne hl]
  exact v _

theorem row_edit (R : Series h D) (k : I) (B : Site h → ListAt h (D k)) (i : Site h) :
    row (Function.update R k B) i = Function.update (row R i) k (B i) := by
  funext l
  by_cases hl : l = k
  · subst l; simp [row]
  simp [row,hl]

theorem Transversal.test (u : Transversal A) (hc : Maps C) (hr : Legal R) (k : I) :
    Test (vary A C R k) := by
  refine ⟨u.wide,?_,?_⟩
  · intro i X Y hd
    apply u.blocked (hc i)
    intro l
    by_cases hl : l = k
    · subst l; rwa [Function.update_self,Function.update_self]
    rw [Function.update_of_ne hl,Function.update_of_ne hl]
    exact hr _ _
  intro B hb
  have hu := u.many hc (hr.edit hb)
  unfold traceOf at hu
  simp_rw [row_edit] at hu
  exact hu

end FracDenom.OddPal
