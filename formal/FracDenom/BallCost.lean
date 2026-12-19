/-
Price, fixed events and separation above an odd cycle value
when deleting balls leaves a planar graph.
-/
import FracDenom.BallRank

open SimpleGraph
namespace FracDenom.Balls
open PlanarEmbed LPBasis

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} [Fintype G.edgeSet] {a : I → V} {L R g t p q : ℕ}

def height (N g k L R : ℕ) := 5*allowance N g k L R+1

variable (hc : G.Connected) (hg : (g:ℕ∞) ≤ G.egirth)
    (hp : IsPlanar (G.induce (Outside G a L)))
    (hl : L < R) (hr : 2*R < g) (hw : 4*R < g ∨ Fintype.card I ≤ 1)
include hc hg hp hl hr hw

omit [DecidableEq V] in
theorem charge : G.edgeFinset.card+1 ≤
    Fintype.card V + allowance (Fintype.card V) g (Fintype.card I) L R := by
  rw [edgeFinset_card,Set.fintypeCard_eq_ncard]
  exact rank hc hg hp hl hr hw

theorem price (hχ : 2 < fracChromaticNumber G) (ht : Two.Loop G t)
    (he : fracChromaticNumber G = (p:ℝ)/q) (hq : 0 < q) (hn : p.Coprime q) :
    let H := height (Fintype.card V) g (Fintype.card I) L R
    2*q < p ∧ p-2*q ≤ rayBound H ∧ q ≤ t*(p-2*q) ∧
      Real.log (p-2*q:ℕ) ≤ (H:ℝ)*Real.log H / 2 ∧
      Real.log q ≤ Real.log t + (H:ℝ)*Real.log H / 2 := by
  obtain ⟨hu,hv,hh⟩ := Excess.denominator hc (charge hc hg hp hl hr hw) hχ he hq hn
  refine ⟨hu,hv,hh t ht,?_,Sweep.logarithm hq ((hh t ht).trans (Nat.mul_le_mul_left _ hv))⟩
  simpa [height] using Sweep.logarithm (q := p-2*q) (a := 1) (by omega)
    (by rw [one_mul]; exact hv : p-2*q ≤ 1*rayBound (height (Fintype.card V) g (Fintype.card I) L R))

theorem event (hχ : 2 < fracChromaticNumber G) (ht : Two.Loop G t)
    {E : Finset (Finset V)} (he : Two.ConstantEvent G E p q)
    (hq : 0 < q) (hn : p.Coprime q) :
    let H := height (Fintype.card V) g (Fintype.card I) L R
    q ≤ t*rayBound H ∧ Real.log q ≤ Real.log t+(H:ℝ)*Real.log H / 2 := by
  have he' := Excess.events hc (charge hc hg hp hl hr hw) hχ ht he hq hn
  exact ⟨he',Sweep.logarithm hq he'⟩

theorem rise (ht : 0 < t) (hi : 2+1/(t:ℝ) < fracChromaticNumber G) :
    let H := height (Fintype.card V) g (Fintype.card I) L R
    1 ≤ (t:ℝ)*(t*rayBound H-1)*(fracChromaticNumber G-(2+1/(t:ℝ))) :=
  Sweep.separation hc (charge hc hg hp hl hr hw) ht hi

end FracDenom.Balls
