/-
Three pair rules arranged in a cycle would force one of the three to be constant.
-/
import FracDenom.MergerTwo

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


theorem System.pulse (p : System U t F) (d : x ≠ y) (a : Varies F x y f) :
    peak F x + one F y f = face F f {x,y} + 1 := by
  obtain ⟨σ,hn⟩ := a
  have hs := p.turn_bound f (P:={x}) (Q:={y}) (by simp [d]) σ
  rw [singleton_union] at hs
  have hp := p.pair d f
  have := below F x f
  have := below F x (turn f {y} σ)
  have := p.gap x f
  have := p.gap x (turn f {y} σ)
  unfold one at *
  omega

theorem System.cycle (p : System U t F) (q : Book F D)
    (r : Quad U x y u v) (h : (D x).src = {u,v})
    (a : (D u).src = ∅) (b : (D v).src = {y,u}) (c : (D y).src = {x,u}) : False := by
  have he (g : Frame X I) : peak F x + one F v g + peak F y + peak F u = t+2 := by
    have hx := p.pulse r.xv ((q x).pair_moves p.size (h.trans (pair_comm u v)) r.uv.symm g)
    have hy := p.pulse r.yu ((q y).pair_moves p.size (c.trans (pair_comm x u)) r.xu.symm g)
    have ht := p.rest_sum g r.complement.1 r.complement.2
    have hu := (q u).fixed a g
    omega
  let g : Frame X I := fun _ => Equiv.refl I
  obtain ⟨σ,hs⟩ := (q v).pair_moves p.size b r.yu g
  have := he g
  have := he (turn g {y} σ)
  unfold one at *
  omega

theorem Trial.chain (p : Trial U t F) (hc : U.card = 4) (q : Book F D)
    (r : Quad U x y u v) (h : (D x).src = {u,v}) (a : (D u).src = ∅) : False := by
  have s := p.toSystem
  have w := r.swap.flip.rotate.flip
  have hv : x ∉ (D v).src := (q x).excludes (q v) s (h.trans (pair_comm u v)) r.uv.symm
  rcases w.omit_one s (q v) hv with b|b
  · exact p.two_constants hc q r h a b
  have hy := (q v).excludes (q y) s b r.yu
  rcases r.swap.rotate.omit_one s (q y) hy with c|c
  · exact p.two_constants hc q w b c a
  exact p.cycle q r h a b c

end FracDenom.Merger
