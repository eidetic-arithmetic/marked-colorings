/-
Two moved marks preserve parity only when they fill the original two rows.
-/
import FracDenom.ControllerStep

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


omit [Fintype I] [Fintype X] in
theorem two_places (hy : y ∈ M.src) (hu : u ∈ M.src) (d : y ≠ u)
    (h : ∀ z ∈ M.src, z ≠ y → z ≠ u → place M g z = place M f z) (r : I) :
    occurrences M g r + ((if place M f u = r then 1 else 0) +
        if place M f y = r then 1 else 0) =
    occurrences M f r + ((if place M g u = r then 1 else 0) +
        if place M g y = r then 1 else 0) := by
  let a := (M.src.erase y).erase u
  have ev (v : Frame X I) :
      occurrences M v r = (a.filter (fun z => place M v z = r)).card +
          (if place M v u = r then 1 else 0) + (if place M v y = r then 1 else 0) := by
    rw [occ_erase hy]
    let B : Marks X I := ⟨M.src.erase y,M.letter⟩
    exact congrArg (· + (if place M v y = r then 1 else 0))
      (occ_erase (M:=B) (mem_erase.mpr ⟨d.symm,hu⟩) v r)
  have e : a.filter (fun z => place M g z = r) = a.filter (fun z => place M f z = r) := by
    apply filter_congr
    intro z hz
    obtain ⟨a',hz⟩ := mem_erase.mp hz
    obtain ⟨b,hz⟩ := mem_erase.mp hz
    rw [h z hz b a']
  rw [ev,ev,e]
  omega

omit [Fintype I] [Fintype X] in
theorem must_fill (hf : Evenly M f) (hg : Evenly M g) (hy : y ∈ M.src) (hu : u ∈ M.src)
    (d : y ≠ u) (e : place M f y ≠ place M f u)
    (h : ∀ z ∈ M.src, z ≠ y → z ≠ u → place M g z = place M f z) :
    place M g u = place M f u ∨ place M g u = place M f y := by
  by_contra! n
  have a := two_places hy hu d h (place M f y)
  have b := two_places hy hu d h (place M f u)
  simp only [e,e.symm,n.1,n.2,↓reduceIte] at a b
  have := hf (place M f y)
  have := hf (place M f u)
  have := hg (place M f y)
  have := hg (place M f u)
  by_cases q : place M g y = place M f y
  · rw [ite_eq_right (q ▸ e : place M g y ≠ place M f u)] at b
    omega
  rw [ite_eq_right q] at a
  omega

omit [Fintype I] [Fintype X] in
theorem fill (hf : Evenly M f) (hy : y ∈ M.src) (hu : u ∈ M.src)
    (d : y ≠ u) (h : ∀ z ∈ M.src, z ≠ y → z ≠ u → place M g z = place M f z)
    (e : place M g u = place M f u ∨ place M g u = place M f y) :
    ∃ σ, Evenly M (turn g {y} σ) := by
  have er (j : I) (r : I) :=
    two_places (f:=f) (g:=turn g {y} (Equiv.swap (place M g y) j)) hy hu d
      (fun z hz a b => by simpa [place_turn,a] using h z hz a b) r
  rcases e with e|e
  · refine ⟨Equiv.swap (place M g y) (place M f y), fun r => ?_⟩
    have he := er (place M f y) r
    simp only [place_turn,mem_singleton,d.symm,↓reduceIte,Equiv.symm_swap,
      Equiv.swap_apply_left,e] at he
    rw [Nat.add_right_cancel he]
    exact hf r
  refine ⟨Equiv.swap (place M g y) (place M f u), fun r => ?_⟩
  have he := er (place M f u) r
  simp only [place_turn,mem_singleton,d.symm,↓reduceIte,Equiv.symm_swap,
    Equiv.swap_apply_left,e] at he
  have := hf r
  omega

end FracDenom.Controller
