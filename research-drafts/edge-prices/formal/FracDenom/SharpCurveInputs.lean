/-
Small choices of factors supply every rational graph value.
-/
import FracDenom.SharpCurveMix
import FracDenom.DistantCell

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}


theorem complete (V : Type) [Fintype V] [DecidableEq V] :
    fracChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  apply le_antisymm
  · simpa using (HasFold.each (⊤ : SimpleGraph V) 1).ratio (by decide)
  have p : (⊤ : SimpleGraph V).IsClique (univ : Finset V) := by
    intro _ _ _ _ h
    exact h
  simpa only [card_univ] using card_le_fracChromaticNumber_of_isClique p

theorem ring_value {n d : ℕ} [NeZero n] (h : Rings.Ratio n d) :
    fracChromaticNumber (Rings.circle n d) = n/(d:ℝ) := by
  apply le_antisymm _ (Distant.circle_lower h)
  let f : Fold (Rings.circle n d) (ZMod n) d :=
    ⟨Rings.arc d,Rings.arc_card h.lt.le,fun _ _ e => Rings.disjoint_of_adj e⟩
  simpa only [ZMod.card] using f.ratio h.den

theorem rational (n d : ℕ) (h : 0 < d) (u : 2*d ≤ n) (p : Nat.Coprime n d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V ≤ n ∧ fracChromaticNumber G = n/(d:ℝ) := by
  rcases u.eq_or_lt with e|e
  · refine ⟨Fin 2,inferInstance,inferInstance,⊤,by simp; omega,?_⟩
    rw [complete,Fintype.card_fin,← e]
    push_cast
    field_simp
  have : NeZero n := ⟨by omega⟩
  exact ⟨ZMod n,inferInstance,inferInstance,Rings.circle n d,(ZMod.card _).le,
    ring_value ⟨h,e,p⟩⟩

end FracDenom.SharpCurve
