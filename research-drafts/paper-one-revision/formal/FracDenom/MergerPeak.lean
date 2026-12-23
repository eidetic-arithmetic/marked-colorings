/-
Separate maxima and the two possible values of a weight.
-/
import FracDenom.MergerUnit

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


noncomputable def peak (F : (X → I) → Finset Ω) (x : X) := univ.sup (one F x)

theorem below (F : (X → I) → Finset Ω) (x : X) (f : Frame X I) : one F x f ≤ peak F x :=
  le_sup (f:=one F x) (mem_univ f)

theorem reaches (F : (X → I) → Finset Ω) (x : X) : ∃ f, one F x f = peak F x := by
  obtain ⟨f,_,h⟩ := exists_max_image univ (one F x) univ_nonempty
  exact ⟨f,le_antisymm (below F x f) (Finset.sup_le h)⟩

theorem System.gap (p : System U t F) (x : X) (f : Frame X I) :
    peak F x ≤ one F x f + 1 := by
  obtain ⟨g,e⟩ := reaches F x
  exact e ▸ p.band x g f

def Varies (F : (X → I) → Finset Ω) (x y : X) (f : Frame X I) :=
  Action F f {x} {y}

theorem System.excludes (p : System U t F) (d : x ≠ y) (a : Varies F x y f) :
    ¬ Varies F y x f := p.exclusive (P:={x}) (Q:={y}) (by simp [d]) a

theorem System.pair (p : System U t F) (d : x ≠ y) (f : Frame X I) :
    face F f {x,y} ≤ one F x f + one F y f ∧ one F x f + one F y f ≤ face F f {x,y} + 1 := by
  simpa only [one,singleton_union] using p.step f (P:={x}) (Q:={y}) (by simp [d])

theorem System.fall (p : System U t F) (d : x ≠ y) (a : Varies F x y f)
    (e : one F x f = peak F x) :
    one F x f + one F y f = face F f {x,y}+1 := by
  have h : ∀ σ, face F (turn f {y} σ) {x} ≤ face F f {x} :=
    fun σ => (below F x _).trans_eq e.symm
  simpa only [one,singleton_union] using p.active (by simp [d]) a h

end FracDenom.Merger
