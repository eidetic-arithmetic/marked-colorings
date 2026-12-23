/-
Parity cannot give a minimum with two marked rows. The merged weight would have to peak at a single match.
-/
import FracDenom.ControllerStuck
import FracDenom.ControllerKeep

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


theorem no_spread (p : System U t F) (hx : x ∈ U) (q : ModTwo F x M)
    (a : Loss F x f) (hy : y ∈ M.src) (hu : u ∈ M.src) :
    place M f y = place M f u := by
  by_contra e
  have d : y ≠ u := fun h => e (by rw [h])
  have r : Profile F x M := .inr ⟨⟨f,a⟩,.inr q⟩
  obtain ⟨vy,dy⟩ := r.inside p hy
  obtain ⟨vu,du⟩ := r.inside p hu
  obtain ⟨k,hk,hl⟩ := third p.size (place M f y) (place M f u)
  let σ := Equiv.swap (place M f u) k
  have hr := stranded (σ:=σ) q a hy hu d e (by simpa [σ] using hk) (by simpa [σ] using hl)
  obtain ⟨τ,high⟩ := match_peak p dy.symm hr (neighbor p a hx vy vu dy.symm du.symm σ)
  let g := turn (turn f {u} σ) {y} τ
  obtain ⟨ρ,hn,he⟩ := choose_high p (P:={x,y}) (Q:={u}) (by simp [du,d.symm]) g
    (place M g u) k
  have hm : place M (turn g {u} ρ) u = place M f u ∨
      place M (turn g {u} ρ) u = place M f y := by
    have hk' : place M (turn g {u} ρ) u ≠ k := by simpa [place_turn] using hn
    rcases only_three q.1 e hk hl (place M (turn g {u} ρ) u) with h|h|h
    · exact .inr h
    · exact .inl h
    exact (hk' h).elim
  obtain ⟨ξ,hξ⟩ := fill ((q.2 _).mp a) hy hu d
    (fun z _ zy zu => by simp [g,place_turn,zy,zu]) hm
  have hr' := r.reacts p.size hy ((q.2 _).mpr hξ)
  have hp := p.pulse dy.symm hr'
  have := below F y (turn g {u} ρ)
  change face F g {x,y} = _ at high
  omega

end FracDenom.Controller
