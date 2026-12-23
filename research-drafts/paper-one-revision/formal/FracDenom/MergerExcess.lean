/-
The three-group rule bounds the cost of a single binary merger by one.
-/
import FracDenom.MergerPlane

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


open Blocks

omit [Fintype X] [Fintype Ω] [Fintype I] in
theorem identity (f : Frame X I) (P : Finset X) : turn f P (Equiv.refl I) = f := by
  funext x
  ext i
  simp [turn_apply]

theorem rest (F : (X → I) → Finset Ω) (f : Frame X I) (d : Disjoint P Q)
    (σ : Equiv.Perm I) :
    face F (turn f Q σ) (P ∪ Q)ᶜ = weight (cycle (cycle (Merger.cube F f P Q))) σ := by
  change axis _ = axis (fun i j => cube F f P Q j (σ j) i)
  apply reindex (Equiv.refl I) (Equiv.refl I)
  intro i j
  unfold cube
  congr 1
  funext x
  by_cases h : x ∈ P
  · simp [mix,square,turn_apply,h,Finset.disjoint_left.mp d h]
  by_cases k : x ∈ Q <;> simp [mix,square,turn_apply,h,k]

theorem System.section_sum (p : System U t F) (f : Frame X I) (d : Disjoint P Q)
    (σ : Equiv.Perm I) :
    face F (turn f Q σ) (P ∪ Q) + weight (cycle (cycle (Merger.cube F f P Q))) σ = t := by
  rw [← rest F f d σ]
  exact p.sum _ _

theorem System.step (p : System U t F) (f : Frame X I) (d : Disjoint P Q) :
    face F f (P ∪ Q) ≤ face F f P + face F f Q ∧
    face F f P + face F f Q ≤ face F f (P ∪ Q) + 1 := by
  let e := Equiv.refl I
  obtain ⟨n,hn,he⟩ := (p.cube f P Q).interval e.symm e e
  have ht := p.section_sum f d e
  rw [← first F f d,← second F f d] at he
  dsimp only [e] at he ht
  simp only [identity] at he ht
  omega

theorem System.hinge (p : System U t F) (f : Frame X I) (d : Disjoint P Q)
    (σ τ : Equiv.Perm I) :
    face F f (P ∪ Q) ≤ face F (turn f Q σ) P + face F (turn f P τ) Q ∧
    face F (turn f Q σ) P + face F (turn f P τ) Q ≤ face F f (P ∪ Q)+1 := by
  obtain ⟨n,hn,he⟩ := (p.cube f P Q).interval σ.symm τ (Equiv.refl I)
  have ht := p.section_sum f d (Equiv.refl I)
  rw [← first F f d,← second F f d] at he
  rw [identity] at ht
  omega

end FracDenom.Merger
