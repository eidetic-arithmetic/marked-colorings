/-
At five positions all but at most one weight must use every other position.
-/
import FracDenom.MergerPigeon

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


theorem Bad.whole (p : Bad U t F f) (hc : U.card = 5)
    (q : Profile F x M) (hx : x ∈ U) (a : Varies F x y f) :
    M.src = U.erase x := by
  apply Subset.antisymm
  · intro z hz
    have := q.inside p.toSystem hz
    exact mem_erase.mpr this.symm
  intro z hz
  exact p.all_used hc hx q a (mem_erase.mp hz).2 (mem_erase.mp hz).1

theorem Bad.whole_or (p : Bad U t F f) (hc : U.card = 5) (q : Book F D)
    (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) (d : x ≠ y) :
    (D x).src = U.erase x ∨ (D y).src = U.erase y := by
  by_cases a : Varies F x y f
  · exact .inl (p.whole hc (q x) hx a)
  by_cases b : Varies F y x f
  · exact .inr (p.whole hc (q y) hy b)
  have g : High F x y f := fun σ => (not_ne_iff.mp fun h => a ⟨σ,h⟩).trans (p.maximum hx)
  have h : High F y x f := fun σ => (not_ne_iff.mp fun h => b ⟨σ,h⟩).trans (p.maximum hy)
  exact (p.trial.needed hx hy d (p.available hc d) g h).elim

omit [Fintype X] [Fintype I] [Fintype Ω] in
theorem others_swap (U : Finset X) (x y : X) : others U x y = others U y x := by
  ext z
  simp only [mem_others]
  grind

omit [Fintype X] [Fintype I] [Fintype Ω] in
theorem whole_erase (hy : y ∈ U) (d : x ≠ y) : U.erase x = insert y (others U x y) := by
  rw [others_swap,others,insert_erase (mem_erase.mpr ⟨d.symm,hy⟩)]

end FracDenom.Merger
