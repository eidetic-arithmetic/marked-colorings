/-
For arbitrary requested girth g, either length g-1 or g
suffices to attain the upper order for both logarithms.
-/
import FracDenom.SpokeEnd

open SimpleGraph
namespace FracDenom.Spokes

theorem target (g N : ℕ) (hg : 2 < g) (hN : Theta.onset ≤ N/g) :
    ∃ (j : ℕ) (G : SimpleGraph (Fin N)) (o x y : Fin N),
      (j = g-1 ∨ j = g) ∧ Output j G o x y (Theta.rate (N/g)) ∧
      (g:ℕ∞) ≤ (G ⊔ edge x y).egirth ∧
      ∀ p q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge x y) = p/(q:ℝ) →
        (Theta.rate (N/g)-Real.log 2)/2 ≤ Real.log (p-2*q:ℕ) ∧
        (Theta.rate (N/g)-3*Real.log 2)/2 ≤ Real.log q-Real.log g := by
  have hh : g-1+1 = g := by omega
  have hm := optimal (h := g-1) (N := N) (by omega) (by rw [hh];exact hN)
  rw [hh] at hm
  obtain ⟨j,G,o,x,y,hj,z,ha⟩ := hm
  refine ⟨j,G,o,x,y,hj,z,?_,?_⟩
  · exact (ENat.natCast_le_natCast.mpr (by omega)).trans z.wide
  intro p q hq he
  obtain ⟨_,_,hl,hu⟩ := ha p q hq he
  have hx := Real.log_le_log (by positivity : (0:ℝ) < g)
    (show (g:ℝ) ≤ 2*j by exact_mod_cast (show g ≤ 2*j by omega))
  have hp : 0 < j := by omega
  rw [Real.log_mul (by norm_num) (by positivity)] at hx
  exact ⟨hl,by linarith⟩

end FracDenom.Spokes
