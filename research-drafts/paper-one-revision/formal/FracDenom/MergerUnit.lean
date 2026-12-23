/-
Every singleton is an instance of the witness theorem, and ignores its own permutation.
-/
import FracDenom.MergerAction

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


noncomputable def focus (F : (X → I) → Finset Ω) (x : X) (i : I) (a : X → I) :=
  F (fun y => if y=x then i else a y)

theorem System.fan (p : System U t F) (x : X) : Fan t (focus F x) := by
  refine ⟨p.size,p.names,fun _ _ => p.lists _,?_⟩
  intro i j v w h e
  apply p.apart
  intro y _
  split
  · exact h
  exact e y

theorem one_amount (F : (X → I) → Finset Ω) (x : X) : one F x = amount (focus F x) := by
  funext f
  apply reindex (f x) (Equiv.refl I)
  intro i j
  unfold focus
  congr 1
  funext y
  by_cases h : y=x <;> simp [mix,row,h]

theorem System.const (p : System U t F) (x : X) (h : ∀ y ∈ U, y ≠ x → f y = g y) :
    one F x f = one F x g := by
  rw [one_amount]
  unfold amount
  congr 1
  funext i j
  apply p.same
  intro y hy
  by_cases e : y=x
  · simp [e]
  simp [row,e,h y hy e]

variable [Fintype X]

theorem System.rule (p : System U t F) (x : X) :
    ∃ (m : ℕ) (A : X → Option I), (∃ f, one F x f = m) ∧ Outcome (one F x) m A := by
  rw [one_amount]
  exact (p.fan x).classify

theorem System.band (p : System U t F) (x : X) (f g : Frame X I) :
    one F x f ≤ one F x g + 1 := by
  rw [one_amount]
  exact (p.fan x).bound f g

end FracDenom.Merger
