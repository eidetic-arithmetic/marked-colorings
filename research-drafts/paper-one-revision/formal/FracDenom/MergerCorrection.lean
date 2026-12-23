/-
At each frame the correction on a cut is either identically zero or monotone and self-dual.
-/
import FracDenom.MergerTotal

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


noncomputable def correction (F : (X → I) → Finset Ω) (f : Frame X I) (P : Finset X) :=
  bill F f P - face F f P

theorem System.correct (p : System U t F) (f : Frame X I) (P : Finset X) :
    face F f P + correction F f P = bill F f P := Nat.add_sub_of_le (p.bound f P)

theorem System.mono (p : System U t F) (f : Frame X I) (h : P ⊆ Q) :
    correction F f P ≤ correction F f Q := by
  have e : P ∪ (Q \ P) = Q := union_sdiff_of_subset h
  have d : Disjoint P (Q \ P) := disjoint_sdiff_self_right
  have hs := (p.step f d).1
  have hb : bill F f (P ∪ (Q \ P)) = bill F f P + bill F f (Q \ P) := sum_union d
  rw [e] at hs hb
  have := p.bound f (Q \ P)
  unfold correction
  omega

theorem System.split (p : System U t F) (f : Frame X I) (h : P ⊆ U) :
    correction F f P + correction F f (U \ P) = bill F f U - t := by
  have e : P ∪ (U \ P) = U := union_sdiff_of_subset h
  have d : Disjoint P (U \ P) := disjoint_sdiff_self_right
  have hs := p.rest_sum f d e
  have hb : bill F f (P ∪ (U \ P)) = bill F f P + bill F f (U \ P) := sum_union d
  rw [e] at hb
  have := p.correct f P
  have := p.correct f (U \ P)
  omega

theorem System.zero_one (p : System U t F) (f : Frame X I) :
    (bill F f U = t ∧ ∀ P ⊆ U, face F f P = bill F f P) ∨
    (bill F f U = t+1 ∧ ∀ P ⊆ U, correction F f P + correction F f (U \ P) = 1) := by
  obtain ⟨a,b,c⟩ := p.total f
  by_cases e : bill F f U = t
  · left
    refine ⟨e,fun P h => ?_⟩
    have := p.split f h
    have := p.correct f P
    omega
  right
  refine ⟨by omega,fun P h => ?_⟩
  rw [p.split f h]
  omega

omit [Fintype X] in
theorem trivial_cut (F : (X → I) → Finset Ω) (f : Frame X I) (x : X) :
    correction F f {x} = 0 := by simp [correction,bill,one]

end FracDenom.Merger
