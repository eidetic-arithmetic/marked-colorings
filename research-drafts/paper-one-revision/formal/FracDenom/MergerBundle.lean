/-
Restrict positions to groups with a fixed internal synchronization.
-/
import FracDenom.MergerCorrection

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


variable {Y : Type}

def group (F : (X → I) → Finset Ω) (r : X → Y) (f : Frame X I) :=
  fun v : Y → I => F (fun x => f x (v (r x)))

def combine (r : X → Y) (f : Frame X I) (g : Frame Y I) : Frame X I :=
  fun x => (g (r x)).trans (f x)

theorem System.group (p : System U t F) (r : X → Y) (f : Frame X I) :
    System (U.image r) t (Merger.group F r f) := by
  refine ⟨p.size,p.names,fun _ => p.lists _,?_,?_⟩
  · intro v w h
    apply p.apart
    exact fun x hx => (f x).injective.ne (h (r x) (mem_image_of_mem r hx))
  intro v w h
  apply p.same
  exact fun x hx => congrArg (f x) (h (r x) (mem_image_of_mem r hx))

theorem System.group_value (p : System U t F) (r : X → Y) (f : Frame X I)
    (g : Frame Y I) (y : Y) :
    one (Merger.group F r f) y g =
      face F (combine r f g) (U.filter fun x => r x = y) := by
  unfold one face
  congr 1
  funext i j
  apply p.same
  intro x hx
  by_cases h : r x=y <;> simp [mix,combine,hx,h]

variable [Fintype Y]

theorem System.groups (p : System U t F) (r : X → Y) (f : Frame X I) :
    ∃ g : Frame Y I,
     (∀ y ∈ U.image r, ∀ g' : Frame Y I,
        face F (combine r f g') (U.filter fun x => r x = y) ≤
        face F (combine r f g) (U.filter fun x => r x = y)) ∧
     (∀ g' : Frame Y I, t ≤ ∑ y ∈ U.image r, face F (combine r f g') (U.filter fun x => r x = y)) ∧
     (∑ y ∈ U.image r, face F (combine r f g) (U.filter fun x => r x = y)) ≤ t+1 := by
  have q := p.group r f
  obtain ⟨g,hg⟩ := q.together
  refine ⟨g,?_,?_,?_⟩
  · intro y hy g'
    rw [← p.group_value,← p.group_value,hg y hy]
    exact below _ _ _
  · intro g'
    simpa only [bill,p.group_value] using q.lower g'
  simpa only [bill,p.group_value] using (bill_le _ g _).trans q.upper

end FracDenom.Merger
