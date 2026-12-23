/-
Record marked positions and their prescribed letters. Their row numbers determine the low frames.
-/
import FracDenom.MergerAvailable

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type}
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


structure Marks (X I : Type) where
  src : Finset X
  letter : X → I

def loc (f : Frame X I) (x : X) (i : I) := (f x).symm i

def place (M : Marks X I) (f : Frame X I) (x : X) := loc f x (M.letter x)

def SameRow (M : Marks X I) (f : Frame X I) :=
  ∃ r, ∀ x ∈ M.src, place M f x = r

noncomputable def occurrences (M : Marks X I) (f : Frame X I) (i : I) :=
  (M.src.filter fun x => place M f x = i).card

def Evenly (M : Marks X I) (f : Frame X I) :=
  ∀ i, occurrences M f i % 2 = M.src.card % 2

theorem place_turn (M : Marks X I) (f : Frame X I) (S : Finset X)
    (σ : Equiv.Perm I) (x : X) :
    place M (turn f S σ) x = if x ∈ S then σ.symm (place M f x) else place M f x := by
  by_cases h : x ∈ S <;> simp [place,loc,turn,h]

theorem marks_of_option [Nonempty I] [Fintype X] (A : X → Option I) :
    ∃ M : Marks X I, M.src = support A ∧
      ∀ (f : Frame X I) i, pile A f i = M.src.filter (fun x => place M f x = i) := by
  let a := Classical.arbitrary I
  refine ⟨⟨support A,fun x => (A x).getD a⟩,rfl,?_⟩
  intro f i
  ext x
  cases h : A x <;> simp [pile,row,place,loc,h,Equiv.symm_apply_eq]

end FracDenom.Merger
