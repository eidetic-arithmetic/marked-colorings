/-
Every order at sufficiently large ratio of order to girth.
One adaptive choice between two exact girths buys the lower
bound on the reduced excess, in addition to the denominator.
-/
import FracDenom.SpokeRate

open SimpleGraph
namespace FracDenom.Spokes
open Theta (TwoConnected)
open PlanarEmbed

theorem all_orders (h N : ℕ) (hh : 0 < h) (hN : Theta.onset ≤ N/(h+1)) :
    ∃ (j : ℕ) (G : SimpleGraph (Fin N)) (o x y : Fin N),
      (j = h ∨ j = h+1) ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      TwoConnected G ∧ TwoConnected (G ⊔ edge x y) ∧
      IsPlanar (G.induce {v | v ≠ o}) ∧ IsPlanar ((G ⊔ edge x y).induce {v | v ≠ o}) ∧
      Away G o 5 ∧ Away (G ⊔ edge x y) o 5 ∧
      G.egirth = ↑(6*j+1:ℕ) ∧ (G ⊔ edge x y).egirth = ↑(6*j+1:ℕ) ∧
      Two.First G (3*j) ∧ Two.First (G ⊔ edge x y) (3*j) ∧
      fracChromaticNumber G = 2+1/(3*(j:ℝ)) ∧
      0 < fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G ∧
      fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G ≤
        2*Real.exp (-(Theta.rate (N/(h+1))))/(9*j) ∧
      ∀ p q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge x y) = p/(q:ℝ) →
        2*q < p ∧ j*(p-2*q) ≤ q ∧
        (Theta.rate (N/(h+1))-Real.log 2)/2 ≤ Real.log (p-2*q:ℕ) ∧
        Real.log j + (Theta.rate (N/(h+1))-Real.log 2)/2 ≤ Real.log q := by
  obtain ⟨j,G,o,x,y,hj,z,ha⟩ := optimal hh hN
  obtain ⟨hu,hv,hw,ht⟩ := z.cycles
  have hp : 0 < j := by omega
  refine ⟨j,G,o,x,y,hj,z.ne,z.missing,z.first,z.second,(z.off.mono le_sup_left).plane,
    z.off.plane,z.degree.mono le_sup_left,z.degree,hu,hw,hv,ht,
    z.before.trans (six j),?_,?_,ha⟩
  · rw [z.before];exact z.rises
  rw [z.before,le_div_iff₀ (by positivity),mul_comm]
  exact z.small

end FracDenom.Spokes
