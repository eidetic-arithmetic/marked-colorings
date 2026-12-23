/-
Fix all factors but one. A transversal then gives a test
on the lists in that factor.
-/
import FracDenom.PentagonTravel

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}

abbrev Tuples {I : Type} (D : I → ℕ) := ∀ k, ListAt (D k)
abbrev Series {I : Type} (D : I → ℕ) := ∀ k, Site → ListAt (D k)

def row (R : Series D) (i : Site) : Tuples D := fun k => R k i
def Legal (R : Series D) := ∀ k, Proper (R k)
def Apart (X Y : Tuples D) := ∀ k, Disjoint (X k).val (Y k).val

structure Transversal (A : Tuples D → Prop) : Prop where
  blocked : ∀ ⦃X Y⦄, Apart X Y → A X → ¬A Y
  hits : ∀ ⦃R⦄, Legal R → ∃ i, A (row R i)

variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}

theorem Transversal.good (h : Transversal A) (hr : Legal R) :
    Good (fun i => A (row R i)) :=
  ⟨h.hits hr,fun i => h.blocked (fun k => hr k i)⟩

noncomputable def initial (D : I → ℕ) (x : I → ℕ) : Series D :=
  fun k => panel 1 (x k)

theorem legal (D : I → ℕ) (x : I → ℕ) : Legal (initial D x) :=
  fun _ => proper_panel 1 _

variable [DecidableEq I]

def vary (A : Tuples D → Prop) (R : Series D) (k : I) (i : Site) (X : ListAt (D k)) :=
  A (Function.update (row R i) k X)

theorem Legal.edit (h : Legal R) {B : Site → ListAt (D k)} (hb : Proper B) :
    Legal (Function.update R k B) := by
  intro l
  by_cases hl : l = k
  · subst l; rwa [Function.update_self]
  rw [Function.update_of_ne hl]
  exact h _

theorem row_edit (R : Series D) (k : I) (B : Site → ListAt (D k)) (i : Site) :
    row (Function.update R k B) i = Function.update (row R i) k (B i) := by
  funext l
  by_cases hl : l = k
  · subst l; simp [row]
  simp [row,hl]

theorem Transversal.test (h : Transversal A) (hr : Legal R) (k : I) :
    Test (vary A R k) := by
  constructor
  · intro i X Y hd
    apply h.blocked
    intro l
    by_cases hl : l = k
    · subst l; rwa [Function.update_self,Function.update_self]
    rw [Function.update_of_ne hl,Function.update_of_ne hl]
    exact hr _ _
  intro B hb
  obtain ⟨i,hi⟩ := h.hits (hr.edit hb)
  rw [row_edit] at hi
  exact ⟨i,hi⟩

end FracDenom.Pentagon
