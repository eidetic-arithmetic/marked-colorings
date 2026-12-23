/-
Two disjoint directed edges force a total of at least two above the fold.
-/
import FracDenom.MergerDrop

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


theorem Arrow.peel (a : Arrow F f y z) (p : System U t F) (hy : y ∈ S) (hz : z ∈ S) :
    face F f S + 1 + bill F f (others S y z) ≤ bill F f S + face F f (others S y z) := by
  obtain ⟨d,e,_⟩ := pair_rest hy hz a.different
  have hs := (p.step f d).1
  rw [e] at hs
  have he : bill F f S = one F y f + one F z f + bill F f (others S y z) :=
    peel_sum (fun w => one F w f) hy hz a.different
  have hn := a.different
  obtain ⟨σ,h⟩ := a
  have hv := p.decrease (P:={z}) (Q:={y}) (by simp [hn.symm]) h
  rw [singleton_union,pair_comm] at hv
  unfold one at he
  omega

theorem Arrow.paid (a : Arrow F f y z) (p : System U t F) (hy : y ∈ S) (hz : z ∈ S) :
    face F f S + 1 ≤ bill F f S := by
  have := a.peel p hy hz
  have := p.bound f (others S y z)
  omega

theorem Arrow.two (a : Arrow F f y z) (b : Arrow F f u v) (p : System U t F)
    (hy : y ∈ U) (hz : z ∈ U) (hu : u ∈ others U y z) (hv : v ∈ others U y z) :
    t+2 ≤ bill F f U := by
  have := a.peel p hy hz
  have := b.paid p hu hv
  have := p.full f (Subset.refl U)
  omega

theorem Best.separate (b : Best F U f) (p : System U t F) (q : Profile F x M)
    (hx : x ∈ U) (a : Loss F x f) (hy : y ∈ M.src) (hu : u ∈ M.src)
    (h : y ≠ u) (r : ¬Arrow F f y u) : t+2 ≤ bill F f U := by
  obtain ⟨v,hv,hvy,av⟩ := b.arrow p q hx a hu y
  obtain ⟨z,hz,hzv,az⟩ := b.arrow p q hx a hy v
  have hzu : z ≠ u := by rintro rfl; exact r az
  exact az.two av p (q.inside p hy).1 hz
    (mem_others.mpr ⟨h.symm,hzu.symm,(q.inside p hu).1⟩) (mem_others.mpr ⟨hvy,hzv.symm,hv⟩)

end FracDenom.Merger
