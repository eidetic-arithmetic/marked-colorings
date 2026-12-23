/-
Simultaneous integral decomposition for all observations supported
on cliques of a single bounded-width spanning supergraph.
-/
import FracDenom.BagEvents

open Finset SimpleGraph
namespace FracDenom.Tree
open LPBasis

variable {V I : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {k t : ℕ} {f : FracColoring G} {J : I → Finset V → Prop}

theorem records [Nonempty V] (w : TreewidthLE H t) (d : G ≤ H) (l : Local H J)
    (hp : f.weight = fracChromaticNumber G) (hc : Clears k f.w)
    (hl : size t (Fintype.card V) < k) :
    ∃ (i j : ℕ) (g h : FracColoring G), 0 < i ∧ i ≤ height t (Fintype.card V) ∧
      0 < j ∧ k = i+j ∧ Clears i g.w ∧ Clears j h.w ∧
      g.weight = fracChromaticNumber G ∧ h.weight = fracChromaticNumber G ∧
      (∀ v, f.TightAt v → g.TightAt v ∧ h.TightAt v) ∧
      ∀ x, (k:ℝ)*events J f x = i*events J g x + j*events J h x := by
  obtain ⟨B,rk,par,r,p⟩ := plan w
  obtain ⟨i,j,g,h,hi,ib,hj,s,u,v,e⟩ := (p.mono d).peel hc hl
  obtain ⟨a,b⟩ := e.opt hi hj s r hp
  refine ⟨i,j,g,h,hi,ib,hj,s,u,v,a,b,
    fun z => e.tight hi hj s z (p.elim.mem z (mem_univ _)),fun x => ?_⟩
  obtain ⟨z,m⟩ := l.bags p x
  classical
  exact e.test z (J x) m

theorem palette (hc : Clears k f.w) : ∃ n : ℕ, (k:ℝ)*f.weight = n := by
  choose z hz using hc
  exact ⟨∑ I, z I,by simp only [FracColoring.weight,mul_sum,hz,Nat.cast_sum]⟩

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {F : Fold G Ω k}

theorem cleared (F : Fold G Ω k) (hk : 0 < k) : Clears k (F.fractional hk).w :=
  fun I => ⟨F.mult I,mul_div_cancel₀ _ (by positivity)⟩

theorem exact_record (hk : 0 < k) (hc : Clears k f.w) (ht : ∀ v, f.TightAt v) :
    ∃ (n : ℕ) (A : Fold G (Fin n) k), (k:ℝ)*f.weight = n ∧ A.fractional hk = f := by
  obtain ⟨n,e⟩ := palette hc
  obtain ⟨A,g⟩ := cleared_fold hk hc e ht
  refine ⟨n,A,e,?_⟩
  have u (x y : FracColoring G) (h : x.w = y.w) : x = y := by
    cases x; cases y; congr
  exact u _ _ g

end FracDenom.Tree
