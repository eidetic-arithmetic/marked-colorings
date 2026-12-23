/-
On an available pair no section can keep both singleton weights at maximum.
-/
import FracDenom.MergerRigid

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


structure Trial (U : Finset X) (t : ℕ) (F : (X → I) → Finset Ω) : Prop extends System U t F where
  reduced : Smaller U t F
  excess : t+2 ≤ ceiling F U

theorem Bad.trial (p : Bad U t F f) : Trial U t F := ⟨p.toSystem,p.reduced,p.fails⟩

def Available (F : (X → I) → Finset Ω) (U : Finset X) (x y : X) :=
  ∀ z ∈ others U x y, ∀ σ : Equiv.Perm I, peak F z ≤ peak (joinAt F x y σ) z

def High (F : (X → I) → Finset Ω) (x y : X) (f : Frame X I) :=
  ∀ σ, one F x (turn f {y} σ) = peak F x

theorem Trial.discount (p : Trial U t F) (hx : x ∈ U) (hy : y ∈ U) (d : x ≠ y)
    (a : Available F U x y) (f : Frame X I) :
    face F f {x,y} + 1 ≤ peak F x + peak F y := by
  let G := Merger.joinAt F x y (ratio f x y)
  have he : peak G x + ceiling G (others U x y) = ceiling G (U.erase y) :=
    add_sum_erase _ _ (mem_erase.mpr ⟨d,hx⟩)
  have hv : face F f {x,y} ≤ peak G x := by
    have hb := below G x f
    unfold G at hb
    rw [bind_one F f d,pin_ratio] at hb
    exact hb
  have hr : ceiling F (others U x y) ≤ ceiling G (others U x y) :=
    sum_le_sum fun z hz => a z hz _
  have hlow := p.excess
  have hhigh : ceiling G (U.erase y) ≤ t+1 := p.reduced x hx y hy d _
  have eq : ceiling F U = peak F x + peak F y + ceiling F (others U x y) :=
    peel_sum (peak F) hx hy d
  omega

theorem Trial.needed (p : Trial U t F) (hx : x ∈ U) (hy : y ∈ U) (d : x ≠ y)
    (a : Available F U x y) (g : High F x y f) (h : High F y x f) : False := by
  obtain ⟨σ,τ,ρ,he⟩ := p.save f (P:={x}) (Q:={y}) (by simp [d])
  rw [singleton_union] at he
  change one F x _ + one F y _ = _ at he
  rw [g σ,h τ] at he
  have := p.discount hx hy d a (turn f {y} ρ)
  omega

end FracDenom.Merger
