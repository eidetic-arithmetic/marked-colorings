/-
On two common positions avoid two matches. On two overlapping pairs impose both matches.
-/
import FracDenom.MergerJoint

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type}
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I}
variable {w a b : X}


variable [Fintype I]

theorem separate_marks (hc : 3 ≤ Fintype.card I) (M N : Marks X I) (d : u ≠ v) :
    ∃ f, place M f u ≠ place M f v ∧ place N f u ≠ place N f v := by
  obtain ⟨σ,h,g⟩ := avoid_inverse hc (M.letter u) (M.letter v) (N.letter u) (N.letter v)
  refine ⟨fun z => if z=u then σ else Equiv.refl I,?_⟩
  simpa [place,loc,d.symm] using And.intro h g

omit [Fintype I] in
theorem align_marks (M N : Marks X I) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :
    ∃ f, place M f u = place M f v ∧ place N f u = place N f w := by
  let σ := Equiv.swap (M.letter v) (M.letter u)
  let τ := Equiv.swap (N.letter w) (N.letter u)
  refine ⟨fun z => if z=v then σ else if z=w then τ else Equiv.refl I,?_⟩
  simp [place,loc,a,b,c.symm,σ,τ]

omit [Fintype I] in
theorem align_one (M : Marks X I) (d : u ≠ v) :
    ∃ f, place M f u = place M f v := by
  let σ := Equiv.swap (M.letter v) (M.letter u)
  refine ⟨fun z => if z=v then σ else Equiv.refl I,?_⟩
  simp [place,loc,d,σ]

omit [Fintype I] in
theorem four_even (e : M.src = {u,v,w,y}) (a : u ≠ v) (b : u ≠ w)
    (c : u ≠ y) (d : v ≠ w) (g : v ≠ y) (h : w ≠ y)
    (r : place M f u = place M f v) (s : place M f w = place M f y) : Evenly M f := by
  intro i
  unfold occurrences
  rw [e]
  by_cases hi : place M f v = i <;> by_cases hj : place M f y = i <;>
    simp [filter_insert,filter_singleton,r,s,hi,hj,a,b,c,d,g,h]

end FracDenom.Merger
