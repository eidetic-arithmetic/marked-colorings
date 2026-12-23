/-
On a section at most one direction can vary. An available increase forces zero defect.
-/
import FracDenom.MergerFree

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


def Action (F : (X → I) → Finset Ω) (f : Frame X I) (P Q : Finset X) :=
  ∃ σ : Equiv.Perm I, face F (turn f Q σ) P ≠ face F f P

theorem System.turn_bound (p : System U t F) (f : Frame X I) (d : Disjoint P Q)
    (σ : Equiv.Perm I) :
    face F f (P ∪ Q) ≤ face F (turn f Q σ) P + face F f Q ∧
    face F (turn f Q σ) P + face F f Q ≤ face F f (P ∪ Q)+1 := by
  simpa only [identity] using p.hinge f d σ (Equiv.refl I)

theorem System.exclusive (p : System U t F) (d : Disjoint P Q)
    (a : Action F f P Q) : ¬ Action F f Q P := by
  obtain ⟨σ,hs⟩ := a
  rintro ⟨τ,ht⟩
  have := p.hinge f d σ τ
  have := p.step f d
  have := p.turn_bound f d σ
  have hv := p.turn_bound f d.symm τ
  rw [union_comm] at hv
  omega

theorem System.increase (p : System U t F) (d : Disjoint P Q)
    (h : face F f P < face F (turn f Q σ) P) :
    face F f P + face F f Q = face F f (P ∪ Q) := by
  have := p.step f d
  have := p.turn_bound f d σ
  omega

theorem System.decrease (p : System U t F) (d : Disjoint P Q)
    (h : face F (turn f Q σ) P < face F f P) :
    face F f P + face F f Q = face F f (P ∪ Q)+1 := by
  have := p.step f d
  have := p.turn_bound f d σ
  omega

theorem System.active (p : System U t F) (d : Disjoint P Q) (a : Action F f P Q)
    (h : ∀ σ, face F (turn f Q σ) P ≤ face F f P) :
    face F f P + face F f Q = face F f (P ∪ Q)+1 := by
  obtain ⟨σ,hn⟩ := a
  exact p.decrease d (lt_of_le_of_ne (h σ) hn)

end FracDenom.Merger
