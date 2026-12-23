/-
At most one weight can vary, for any number of positions.
-/
import FracDenom.ControllerCompress

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


theorem apart_all (p : System U t F) (hx : x ∈ U) (hy : y ∈ U) (d : x ≠ y)
    (s : S ⊆ U) (l : Loss F x f) : ¬ Loss F y (turn f S σ) := by
  by_cases e : x ∈ S
  · have h : turn f S σ = turn (turn f {x} σ) (S.erase x) σ := by
      funext z
      by_cases hz : z=x
      · simp [hz,e,turn]
      simp [hz,turn]
    rw [h]
    apply apart p hx hy d ((erase_subset x S).trans s) (by simp)
    unfold Loss
    rw [own p]
    exact l
  exact apart p hx hy d s e l

theorem unique (p : System U t F) (hx : x ∈ U) (h : ¬Fixed F x)
    (hy : y ∈ U) (d : y ≠ x) : Fixed F y := by
  by_contra a
  obtain ⟨M,r⟩ := uniform p hx h
  obtain ⟨N,q⟩ := uniform p hy a
  obtain ⟨f,l⟩ := r.moves
  have n : ¬ SameRow N f := fun u => d (p.single_loss hy hx ((q.rule f).mpr u) l)
  obtain ⟨g,S,i,j,s,m,_,e⟩ := pack p.size ((r.rule f).mp l) n
  exact apart_all p hx hy d.symm ((s.trans (q.inside p)).trans (erase_subset _ _))
    ((r.rule _).mpr m) ((q.rule _).mpr (e (Equiv.swap i j) (Equiv.swap_apply_left ..)))

end FracDenom.Controller
