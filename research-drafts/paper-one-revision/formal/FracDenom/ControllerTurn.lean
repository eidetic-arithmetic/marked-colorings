/-
An alignment condition along cyclic turns holds once, always, or never.
-/
import FracDenom.ControllerRotor
import FracDenom.ControllerMatrix

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


omit [Fintype X] [Fintype I] in
theorem thin (D : Rotor I) (M : Marks X I) (f : Frame X I) (S : Finset X) :
    Thin (fun h => SameRow M (turn f S (D.shift h))) := by
  rintro a b ab ⟨i,hi⟩ ⟨j,hj⟩ d
  by_cases h : M.src ⊆ S
  · refine ⟨(D.shift d).symm ((D.shift a) i),fun z hz => ?_⟩
    have he := hi z hz
    rw [place_turn,ite_eq_left (h hz),Equiv.symm_apply_eq] at he
    rw [place_turn,ite_eq_left (h hz),he]
  obtain ⟨x,hx,hn⟩ := not_subset.mp h
  have ij : i=j := by
    have a' := hi x hx
    have b' := hj x hx
    simp only [place_turn,ite_eq_right hn] at a' b'
    exact a'.symm.trans b'
  refine ⟨i,fun z hz => ?_⟩
  have e := hi z hz
  have u := hj z hz
  by_cases he : z ∈ S
  · rw [place_turn,ite_eq_left he,ij] at e
    rw [place_turn,ite_eq_left he] at u
    obtain ⟨r,hr⟩ := D.inverse (place M f z) j
    exact (ab (((hr a).mp e).trans ((hr b).mp u).symm)).elim
  simpa [place_turn,he] using e

end FracDenom.Controller
