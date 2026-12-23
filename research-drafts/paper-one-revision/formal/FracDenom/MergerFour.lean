/-
Eliminate the last possible size for a first counterexample.
-/
import FracDenom.MergerCycle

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


theorem Trial.four (p : Trial U t F) (hc : U.card = 4) : False := by
  obtain ⟨D,q⟩ := p.book
  obtain ⟨x,hx,h⟩ := p.double q hc
  obtain ⟨u,v,d,e⟩ := card_eq_two.mp h
  have s := p.toSystem
  obtain ⟨hu,ux⟩ := (q x).inside (y:=u) s (by simp [e])
  obtain ⟨hv,vx⟩ := (q x).inside (y:=v) s (by simp [e])
  obtain ⟨y,r⟩ := quad_last hc hx hu hv d ux vx
  have e' := e.trans (pair_comm _ _)
  have a := (q x).excludes (q u) s e d
  have b := (q x).excludes (q v) s e' d.symm
  rcases r.flip.rotate.flip.omit_one s (q u) a with g|g
  · exact p.chain hc q r e g
  rcases r.swap.flip.rotate.flip.omit_one s (q v) b with k|k
  · exact p.chain hc q r.swap e' k
  exact (q u).excludes (q v) s (g.trans (pair_comm _ _)) r.yv.symm (by simp [k])

theorem Trial.impossible (p : Trial U t F) : False := by
  obtain ⟨g,h⟩ := p.bad
  exact h.sizes.elim p.four h.five

end FracDenom.Merger
