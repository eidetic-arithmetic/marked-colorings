/-
Exponential denominators and an inverse exponential one-edge
increase at exact treewidth three, with sharp rounding at all folds.
-/
import FracDenom.HalfValue

open SimpleGraph
namespace FracDenom.Halves
open PlanarEmbed PlanarTileGrid
open Theta (TwoConnected)

variable {N t : ℕ}

theorem threshold (ht : 0 < t) (hn : 20*t+14 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (x y : Fin N),
      x ≠ y ∧ ¬ G.Adj x y ∧
      IsPlanar G ∧ IsPlanar (G ⊔ edge x y) ∧
      TwoConnected G ∧ TwoConnected (G ⊔ edge x y) ∧
      DegLE G 9 ∧ DegLE (G ⊔ edge x y) 9 ∧
      TreewidthLE G 3 ∧ ¬ TreewidthLE G 2 ∧
      TreewidthLE (G ⊔ edge x y) 3 ∧ ¬ TreewidthLE (G ⊔ edge x y) 2 ∧
      (∀ k, foldPrice G k = Rings.roundUp 8 3 k ∧
        foldPrice (G ⊔ edge x y) k = Rings.roundUp (num t) (den t) k) ∧
      0 < den t ∧ Nat.Coprime (num t) (den t) ∧ 3*num t = 8*den t+1 ∧
      fracChromaticNumber G = 8/3 ∧ fracChromaticNumber (G ⊔ edge x y) = (num t : ℝ)/den t ∧
      fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G = 1/(3*(den t : ℝ)) := by
  obtain ⟨G,x,y,h⟩ := build ht hn
  exact ⟨G,x,y,h.ne,h.missing,isPlanar_mono le_sup_left h.plane,h.plane,
    h.full,h.joined,DegLE.mono le_sup_left h.degree,h.degree,h.width.mono le_sup_left,
    h.first,h.width,h.last,h.price,den_pos t,reduced t,determinant t,h.values⟩

theorem exponential (hn : 34 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (x y : Fin N) (p q : ℕ),
      Witness G x y ((N-14)/20) ∧
      2^(N/20) ≤ q ∧ 0 < q ∧ Nat.Coprime p q ∧
      fracChromaticNumber (G ⊔ edge x y) = (p : ℝ)/q ∧
      0 < fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G ∧
      fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G ≤ 1/(3*(2:ℝ)^(N/20)) := by
  let t := (N-14)/20
  obtain ⟨G,x,y,h⟩ := build (t := t) (N := N) (by unfold t; omega) (by unfold t; omega)
  have hh : 2^(N/20) ≤ den t := calc
    _ ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
    _ = 4*2^t := by ring
    _ ≤ _ := (den_growth t).1
  obtain ⟨_,hv,hg⟩ := h.values
  refine ⟨G,x,y,num t,den t,h,hh,den_pos t,reduced t,hv,?_⟩
  have hp : (2:ℝ)^(N/20) ≤ den t := by exact_mod_cast hh
  have hq : (0:ℝ) < den t := by exact_mod_cast den_pos t
  rw [hg]
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by gcongr)⟩

end FracDenom.Halves
