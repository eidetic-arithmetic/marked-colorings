/-
At a total of at most one above the fold, maximizing the sum maximizes every position.
-/
import FracDenom.MergerEdges

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


theorem Best.joint (b : Best F U f) (p : System U t F) (h : bill F f U ≤ t+1)
    (hx : x ∈ U) : one F x f = peak F x := by
  apply not_loss.mp
  intro a
  obtain ⟨M,q⟩ := p.profile x
  obtain ⟨y,hy,u,hu,hn⟩ := one_lt_card.mp (q.two a)
  by_cases e : Arrow F f y u
  · have r : ¬Arrow F f u y := fun g => p.excludes hn.symm e.varies g.varies
    have := b.separate p q hx a hu hy hn.symm r
    omega
  have := b.separate p q hx a hy hu hn e
  omega

theorem Best.total (b : Best F U f) (p : System U t F) (h : bill F f U ≤ t+1) :
    bill F f U = ceiling F U :=
  sum_congr rfl (fun _ hx => b.joint p h hx)

theorem best (F : (X → I) → Finset Ω) (U : Finset X) : ∃ f, Best F U f := by
  obtain ⟨f,_,h⟩ := exists_max_image univ (fun g => bill F g U) univ_nonempty
  exact ⟨f,fun g => h g (mem_univ _)⟩

theorem Trial.bad (p : Trial U t F) : ∃ f, Bad U t F f := by
  obtain ⟨f,b⟩ := best F U
  refine ⟨f,p.toSystem,p.reduced,?_⟩
  by_contra! h
  have := b.total p.toSystem (by omega)
  have := p.excess
  omega

end FracDenom.Merger
