/-
The numerical and alignment conditions on the full table of singleton weights.
-/
import FracDenom.ControllerFlat
import FracDenom.ControllerActive

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


def Fits (U : Finset X) (t : ℕ) (W : X → Frame X I → ℕ) :=
  ∃ a : X → ℕ,
    ((∑ x ∈ U, a x) = t ∧ ∀ x ∈ U, ∀ f, W x f = a x) ∨
    ((∑ x ∈ U, a x) = t+1 ∧ ∃ x ∈ U, ∃ M : Marks X I,
      M.src ⊆ U.erase x ∧ 2 ≤ M.src.card ∧ M.src.card ≤ t ∧
      0 < a x ∧ (∀ y ∈ M.src, 0 < a y) ∧
      (∀ y ∈ U, y ≠ x → ∀ f, W y f = a y) ∧
      ∀ f, W x f + (if SameRow M f then 1 else 0) = a x)

theorem necessary (p : System U t F) : Fits U t (one F) := by
  refine ⟨peak F,?_⟩
  by_cases h : ∀ x ∈ U, Fixed F x
  · exact .inl ⟨flat p h,h⟩
  push Not at h
  obtain ⟨x,hx,q⟩ := h
  obtain ⟨M,r⟩ := uniform p hx q
  have ht := p.dichotomy.resolve_left (fun a => q (a.2 x hx))
  refine .inr ⟨ht,x,hx,M,r.inside p,r.size,r.bound p hx,
    Nat.zero_lt_of_lt r.moves.choose_spec,fun _ => r.positive p,fun _ =>
      unique p hx q,?_⟩
  intro f
  split
  next e =>
    have a := (r.rule f).mpr e
    exact le_antisymm (Nat.succ_le_of_lt a) (p.gap x f)
  next e => exact not_loss.mp ((r.rule f).not.mpr e)

end FracDenom.Controller
