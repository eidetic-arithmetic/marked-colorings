/-
The low frames are exactly those selected by a common row or, at three, by parity.
-/
import FracDenom.WitnessFan

open Finset SimpleGraph
namespace FracDenom.Witness


open Majority Median Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {G : I → I → Finset Ω}
variable {t b r : ℕ}
variable {X : Type} {F : I → (X → I) → Finset Ω}
variable {f : Frame X I} {S : Finset X} {m : ℕ}


theorem Fan.rule (p : Fan t F) (h : ∀ g, m ≤ amount F g) :
    Rule (score t F) (amount F) m := by
  refine ⟨p.size,h,?_,?_,p.section⟩
  · intro g j
    exact (reading (p.grid g) p.size p.names).bound j
  exact fun g j => (reading (p.grid g) p.size p.names).attain j

variable [Fintype X] {W : Frame X I → ℕ} {A : X → Option I}

theorem Outcome.band (q : Outcome W m A) (g : Frame X I) : W g = m ∨ W g = m+1 := by
  rcases q with q|⟨_,e,q⟩
  · rw [q]
    split <;> simp
  rw [q]
  split <;> simp

theorem Fan.classify (p : Fan t F) :
    ∃ (m : ℕ) (A : X → Option I), (∃ f, amount F f = m) ∧ Outcome (amount F) m A := by
  obtain ⟨f,_,hf⟩ := exists_min_image univ (amount F) univ_nonempty
  have q : Low (score t F) (amount F) (amount F f) f :=
    ⟨p.rule (fun g => hf g (mem_univ _)),rfl⟩
  obtain ⟨A,h⟩ := q.outcome
  exact ⟨_,A,⟨f,rfl⟩,h⟩

theorem Fan.bound (p : Fan t F) (f g : Frame X I) : amount F f ≤ amount F g + 1 := by
  obtain ⟨m,A,_,h⟩ := p.classify
  have := h.band f
  have := h.band g
  omega

end FracDenom.Witness
