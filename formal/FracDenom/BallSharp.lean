/-
The order and girth enter the excess bound only through
their integer quotient. For the denominator, subtract log g.
-/
import FracDenom.BallCost
import FracDenom.TwoSpan

open SimpleGraph
namespace FracDenom.Balls
open PlanarEmbed LPBasis

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {g N t p q : ℕ} {o : V}

theorem rounded (N : ℕ) (hg : 2 < g) :
    2*N/(g-2)+N/((g-1)/2) ≤ 10*(N/g+1) := by
  have hn := Nat.lt_mul_div_succ N (show 0 < g by omega)
  have h₁ : 2*N/(g-2) ≤ 6*(N/g+1) := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < g-2)).mpr
    nlinarith [Nat.mul_le_mul_right (N/g+1) (show 2*g ≤ (g-2)*6 by omega)]
  have h₂ : N/((g-1)/2) ≤ 4*(N/g+1) := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < (g-1)/2)).mpr
    nlinarith [Nat.mul_le_mul_right (N/g+1) (show g ≤ (g-1)/2*4 by omega)]
  omega

theorem first (hc : G.Connected) (hχ : 2 < fracChromaticNumber G) :
    ∃ a, Two.First G a := by
  let _ := hc.nonempty
  apply (Two.alternatives G).resolve_left
  intro hh
  exact hχ.not_ge (by simpa using (Two.bipartite hc hh).ratio (by decide))

theorem upper (hc : G.Connected) (hg : (g:ℕ∞) ≤ G.egirth)
    (hp : IsPlanar (G.induce {v | v ≠ o})) (hl : 2 < g)
    (hχ : 2 < fracChromaticNumber G)
    (he : fracChromaticNumber G = (p:ℝ)/q) (hq : 0 < q) (hn : p.Coprime q) :
    let M := Fintype.card V/g
    let Y := 50*M+51
    Real.log (p-2*q:ℕ) ≤ (Y:ℝ)*Real.log Y/2 ∧
      Real.log q - Real.log g ≤ Real.log ((M:ℝ)+1)+(Y:ℝ)*Real.log Y/2 := by
  classical
  let M := Fintype.card V/g
  have hr : G.edgeFinset.card+1 ≤ Fintype.card V+10*(M+1) := by
    rw [edgeFinset_card,Set.fintypeCard_eq_ncard]
    exact (apex hc hg hp hl).trans (Nat.add_le_add_left (rounded _ hl) _)
  obtain ⟨a,ha⟩ := first hc hχ
  obtain ⟨h₁,h₂,h₃⟩ := Excess.denominator hc hr hχ he hq hn
  have hv : p-2*q ≤ 1*rayBound (50*M+51) := by
    rw [one_mul,show 50*M+51 = 5*(10*(M+1))+1 by ring];exact h₂
  have hz := Sweep.logarithm (show 0 < p-2*q by omega) hv
  rw [Nat.cast_one,Real.log_one,zero_add] at hz
  have hs : a ≤ g*(M+1) := (show a ≤ Fintype.card V by have := ha.size;omega).trans
    (Nat.lt_mul_div_succ _ (by omega : 0 < g)).le
  have hk := (h₃ a ha.1).trans (Nat.mul_le_mul_right _ hs)
  have hu := Real.log_le_log (by positivity : (0:ℝ)<q)
    (show (q:ℝ) ≤ g*((M:ℝ)+1)*(p-2*q:ℕ) by exact_mod_cast hk)
  have hd : 0 < p-2*q := by omega
  have hg' : 0 < g := by omega
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at hu
  exact ⟨hz,by unfold M at *;linarith⟩

end FracDenom.Balls
