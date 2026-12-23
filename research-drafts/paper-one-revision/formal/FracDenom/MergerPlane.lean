/-
Restrict to two disjoint groups and their complement.
-/
import FracDenom.MergerAxis

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


open Blocks

noncomputable def square (f : Frame X I) (P Q : Finset X) (i j k : I) : X → I :=
  fun x => if x ∈ P then f x i else if x ∈ Q then f x j else f x k

noncomputable def cube (F : (X → I) → Finset Ω) (f : Frame X I) (P Q : Finset X) :=
  fun i j k => F (square f P Q i j k)

theorem System.cube (p : System U t F) (f : Frame X I) (P Q : Finset X) :
    Majority.Cube t (cube F f P Q) := by
  refine ⟨p.size,p.names,fun _ _ _ => p.lists _,?_⟩
  intro i j k i' j' k' a b c
  apply p.apart
  intro x _
  unfold square
  split
  · exact (f x).injective.ne a
  split
  · exact (f x).injective.ne b
  exact (f x).injective.ne c

theorem along (F : (X → I) → Finset Ω) (f : Frame X I) (P : Finset X) (σ : Equiv.Perm I) :
    face F (turn f P σ) P = face F f P := by
  apply reindex σ (Equiv.refl I)
  intro i j
  congr 1
  funext x
  by_cases h : x ∈ P <;> simp [mix,turn_apply,h]

theorem first (F : (X → I) → Finset Ω) (f : Frame X I) (d : Disjoint P Q)
    (σ : Equiv.Perm I) :
    face F (turn f Q σ) P = weight (cube F f P Q) σ.symm := by
  change axis _ = axis (fun i j => cube F f P Q i j (σ.symm j))
  apply reindex (Equiv.refl I) σ
  intro i j
  unfold cube
  congr 1
  funext x
  by_cases h : x ∈ P
  · simp [mix,square,turn_apply,h,Finset.disjoint_left.mp d h]
  simp [mix,square,turn_apply,h]

theorem second (F : (X → I) → Finset Ω) (f : Frame X I) (d : Disjoint P Q)
    (σ : Equiv.Perm I) :
    face F (turn f P σ) Q = weight (cycle (cube F f P Q)) σ := by
  change axis _ = axis (fun i j => cube F f P Q (σ j) i j)
  apply reindex (Equiv.refl I) (Equiv.refl I)
  intro i j
  unfold cube
  congr 1
  funext x
  by_cases h : x ∈ P
  · simp [mix,square,turn_apply,h,Finset.disjoint_left.mp d h]
  simp [mix,square,turn_apply,h]

end FracDenom.Merger
