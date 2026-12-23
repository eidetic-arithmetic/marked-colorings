/-
The total cost of separating any number of groups is at most one, including separate maxima.
-/
import FracDenom.MergerFour

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}
variable {D : X → Marks X I} {w a b : X}


theorem System.upper (p : System U t F) : ceiling F U ≤ t+1 := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    by_contra! h
    apply Trial.impossible (U:=U) (F:=F) (t:=t)
    refine ⟨p,?_,h⟩
    intro x hx y hy d σ
    exact ih (U.erase y) (erase_ssubset hy) (p.joinAt hx d σ)

theorem System.total (p : System U t F) (f : Frame X I) :
    t ≤ bill F f U ∧ bill F f U ≤ ceiling F U ∧ ceiling F U ≤ t+1 :=
  ⟨p.lower f,bill_le F f U,p.upper⟩

theorem System.together (p : System U t F) :
    ∃ f, ∀ x ∈ U, one F x f = peak F x := by
  obtain ⟨f,h⟩ := best F U
  exact ⟨f,fun _ => h.joint p ((bill_le _ _ _).trans p.upper)⟩

theorem System.single_loss (p : System U t F) (hx : x ∈ U) (hy : y ∈ U)
    (a : Loss F x f) (b : Loss F y f) : x=y := by
  by_contra d
  obtain ⟨l,_,h⟩ := p.total f
  unfold ceiling at h
  unfold bill at l
  rw [peel_sum _ hx hy d] at h l
  have hs := bill_le F f (others U x y)
  unfold bill ceiling at hs
  unfold Loss at a b
  omega

theorem System.dichotomy (p : System U t F) :
    (ceiling F U = t ∧ ∀ x ∈ U, Fixed F x) ∨ ceiling F U = t+1 := by
  obtain ⟨g,_,_⟩ := p.total (fun _ => Equiv.refl I)
  have := (bill_le F (fun _ => Equiv.refl I) U)
  have := p.upper
  by_cases e : ceiling F U = t
  · refine .inl ⟨e,fun x hx f => ?_⟩
    apply not_loss.mp
    intro h
    have hs : bill F f U < ceiling F U :=
      sum_lt_sum (fun i _ => below F i f) ⟨x,hx,h⟩
    have := p.lower f
    omega
  exact .inr (by omega)

end FracDenom.Merger
