/-
Prescribe two separated exchanges with the common row in the
middle. The two directions can be specified independently.
-/
import FracDenom.StarMiddle

open Finset SimpleGraph
namespace FracDenom.Stars
open Palettes Rings

variable {p k n t m s : ℕ} {Ω V : Type}

variable [NeZero p]

def Offers (p k m s : ℕ) [NeZero p] :=
  ∀ ⦃a b x y : Fin m⦄ ⦃X Y Z : Finset (Fin m)⦄, X.card = s → Change a b X Y → Change x y X Z →
    a ≠ x → b ≠ y → ∃ f : Fold (circle p k) (Fin m) s,
      f.colors 0 = Y ∧ f.colors 1 = X ∧ f.colors 2 = Z

omit [NeZero p] in
theorem two {x y : Ω} (h : x ≠ y) : Function.Injective ![x,y] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h,h.symm]

theorem arrange [Fintype Ω] {a b x y : Ω}
    (f : Fold (circle p k) Ω s) (hc : Fintype.card Ω = m)
    (e : Change a b (f.colors 1) (f.colors 0)) (g : Change x y (f.colors 1) (f.colors 2))
    (hx : a ≠ x) (hy : b ≠ y) : Offers p k m s := by
  classical
  intro A B C D X Y Z hs r w h₁ h₂
  obtain ⟨q,hq,ho,hi⟩ := Farey.arrange (hc.trans (Fintype.card_fin _).symm)
    ((f.size 1).trans hs.symm) (two hx) (two h₁) (two hy) (two h₂)
    (by intro i; fin_cases i <;> simp [e.old,g.old])
    (by intro i; fin_cases i <;> simp [r.old,w.old])
    (by intro i; fin_cases i <;> simp [e.fresh,g.fresh])
    (by intro i; fin_cases i <;> simp [r.fresh,w.fresh])
  have ha : q a = A := ho 0
  have hb : q b = B := hi 0
  have hC : q x = C := ho 1
  have hD : q y = D := hi 1
  have u := Farey.moved q e
  have v := Farey.moved q g
  rw [ha,hb,hq] at u
  rw [hC,hD,hq] at v
  exact ⟨f.relabel q,u.unique r,hq,v.unique w⟩

end FracDenom.Stars
