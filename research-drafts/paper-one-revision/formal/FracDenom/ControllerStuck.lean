/-
Moving one of two separated marks to the third row forces zero cost on a section.
-/
import FracDenom.ControllerPair

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


theorem stranded (q : ModTwo F x M) (a : Loss F x f) (hy : y ∈ M.src)
    (hu : u ∈ M.src) (d : y ≠ u) (e : place M f y ≠ place M f u)
    (r : σ.symm (place M f u) ≠ place M f y)
    (s : σ.symm (place M f u) ≠ place M f u) : High F x y (turn f {u} σ) := by
  intro τ
  apply not_loss.mp
  intro b
  have hv := must_fill ((q.2 f).mp a) ((q.2 _).mp b) hy hu d e
    (fun z _ zy zu => by simp [place_turn,zy,zu])
  simp [place_turn,d.symm,r,s] at hv

theorem neighbor (p : System U t F) (a : Loss F x f)
    (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U) (d : x ≠ y) (e : x ≠ u)
    (σ : Equiv.Perm I) : High F y x (turn f {u} σ) := by
  intro τ
  have he : turn (turn f {u} σ) {x} τ = turn (turn f {x} τ) {u} σ := by
    funext z
    by_cases hz : z=x
    · simp [hz,turn,e]
    simp [turn,hz]
  rw [he]
  have l : Loss F x (turn f {x} τ) := by
    unfold Loss
    rw [own p]
    exact a
  exact not_loss.mp (apart p hx hy d (singleton_subset_iff.mpr hu) (by simp [e]) l)

theorem match_peak (p : System U t F) (d : x ≠ y) (h : High F x y f) (k : High F y x f) :
    ∃ σ : Equiv.Perm I, face F (turn f {y} σ) {x,y} = peak F x + peak F y := by
  obtain ⟨σ,τ,ρ,he⟩ := p.save f (P:={x}) (Q:={y}) (by simp [d])
  rw [singleton_union] at he
  exact ⟨ρ,he.symm.trans (congrArg₂ (· + ·) (h σ) (k τ))⟩

end FracDenom.Controller
