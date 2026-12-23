/-
Products of Kneser palettes with one additional circular factor.
-/
import FracDenom.OrbitTravel

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}

abbrev Tuples {I : Type} (p : Band) (D : I → ℕ) := ∀ k, ListAt p (D k)
abbrev Series {I : Type} (p : Band) (D : I → ℕ) := ∀ k, Site p → ListAt p (D k)
abbrev Extra (p : Band) := Color p

def row (R : Series p D) (i : Site p) : Tuples p D := fun k => R k i
def Legal (R : Series p D) := ∀ k, Proper (R k)
def Apart (X Y : Tuples p D) := ∀ k, Disjoint (X k).val (Y k).val

noncomputable def traceOf (A : Extra p → Tuples p D → Prop) (C : Site p → Extra p)
    (R : Series p D) := track fun i => A (C i) (row R i)

structure Transversal (A : Extra p → Tuples p D → Prop) : Prop where
  wide : 2 ≤ p.h
  blocked : ∀ ⦃x y X Y⦄, Near x y → Apart X Y → A x X → ¬A y Y
  many : ∀ ⦃C R⦄, Maps C → Legal R → p.h ≤ (traceOf A C R).card + 1

variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}

theorem trace_mem : i ∈ traceOf A C R ↔ A (C i) (row R i) := mem_track

theorem Transversal.rich (u : Transversal A) (hc : Maps C) (hr : Legal R) :
    Rich (traceOf A C R) := by
  refine ⟨?_,u.many hc hr⟩
  intro i j he hi hj
  exact u.blocked (hc he) (fun k => hr k he) (trace_mem.mp hi) (trace_mem.mp hj)

variable [DecidableEq I]

def vary (A : Extra p → Tuples p D → Prop) (C : Site p → Extra p)
    (R : Series p D) (k : I) (i : Site p) (X : ListAt p (D k)) :=
  A (C i) (Function.update (row R i) k X)

theorem Legal.edit (v : Legal R) {B : Site p → ListAt p (D k)} (hb : Proper B) :
    Legal (Function.update R k B) := by
  intro l
  by_cases hl : l = k
  · subst l; rwa [Function.update_self]
  rw [Function.update_of_ne hl]
  exact v _

theorem row_edit (R : Series p D) (k : I) (B : Site p → ListAt p (D k)) (i : Site p) :
    row (Function.update R k B) i = Function.update (row R i) k (B i) := by
  funext l
  by_cases hl : l = k
  · subst l; simp [row]
  simp [row,hl]

theorem Transversal.test (u : Transversal A) (hc : Maps C) (hr : Legal R) (k : I) :
    Test (vary A C R k) := by
  refine ⟨u.wide,?_,?_⟩
  · intro i j X Y he hd
    apply u.blocked (hc he)
    intro l
    by_cases hl : l = k
    · subst l; rwa [Function.update_self,Function.update_self]
    rw [Function.update_of_ne hl,Function.update_of_ne hl]
    exact hr _ he
  intro B hb
  have hu := u.many hc (hr.edit hb)
  unfold traceOf at hu
  simp_rw [row_edit] at hu
  exact hu

end FracDenom.Orbit
