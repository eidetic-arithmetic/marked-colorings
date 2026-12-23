/-
The maximum is independent of the split. The larger weight persists under both orders.
-/
import FracDenom.TwoBlockProfile

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
open Majority Witness
variable {Ω : Type} [Fintype I] [Fintype V] [Fintype Ω]
variable {F : I → Finset V → Finset Ω} {G : I → I → Finset Ω}
variable {t α β h : ℕ} {l : Ω → Option (V ⊕ I)} {P : V → ℕ} {R : I → ℕ}
variable {M N : Finset Ω} {T : Ω → I → Finset (Finset V)} {o o₁ o₂ : Ω} {f : Ω → I}

omit [Fintype V] in
theorem Profile.span (q : Profile F α) (g : Split A C) :
    α ≤ value F A C ∧ value F A C ≤ α+1 := by
  cases q with
  | majority _ _ _ _ _ _ h _ => exact h.rise g
  | pair _ _ _ h _ => exact h.rise g
  | corner _ _ _ _ _ _ _ h _ => exact h.rise g

omit [Fintype V] in
theorem Profile.peak (q : Profile F α) (g : Split A C) :
    max (value F A C) (value F C A) = α+1 := by
  cases q with
  | majority a b d _ _ _ h _ =>
    exact h.large g (fun i j => (g.two a b d).mp j i)
  | pair _ _ _ h _ => exact h.large g g.no_both
  | corner _ _ _ _ _ _ _ h _ => exact h.large g (test_disjoint g)

theorem interval (p : EdgeGrid.Array t F) (g : Split A C) :
    value F A C ≤ value F C A+1 := by
  rcases classify p with ⟨_,h⟩|⟨_,h⟩
  · rw [h g,h g.symm]; omega
  have := h.span g
  have := h.span g.symm
  omega

theorem peak (p : EdgeGrid.Array t F) (g : Split A C) (z : Split B D) :
    max (value F A C) (value F C A) = max (value F B D) (value F D B) := by
  rcases classify p with ⟨_,h⟩|⟨_,h⟩
  · rw [h g,h g.symm,h z,h z.symm]
  rw [h.peak g,h.peak z]

theorem unequal (p : EdgeGrid.Array t F) (g : Split A C) (l : value F A C < value F C A) :
    Profile F (value F A C) := by
  rcases classify p with ⟨_,h⟩|⟨n,h⟩
  · rw [h g,h g.symm] at l
    omega
  have := h.span g
  have := h.span g.symm
  rw [show value F A C = n by omega]
  exact h

theorem stable (p : EdgeGrid.Array t F) (g : Split A C) (l : value F A C < value F C A)
    (z : Split B D) (s : ∀ v, Has A v → Has B v) : value F D B = value F C A := by
  have u := unequal p g l
  have k := interval p g.symm
  rw [show value F C A = value F A C + 1 by omega]
  cases u with
  | majority a b d _ _ _ h _ =>
    have v : Two A a b d := (h.small g).mp le_rfl
    apply h.high z.symm
    apply mt (z.two a b d).mp
    exact not_not.mpr (by unfold Two Both at v ⊢; grind)
  | pair a b _ h _ =>
    have v : Both A a b := (h.small g).mp le_rfl
    exact h.high z.symm (z.no_both ⟨s a v.1,s b v.2⟩)
  | corner a b d r _ _ _ h _ =>
    have v := test_two (show Test A C a b d r from (h.small g).mp le_rfl)
    have w : Two B a b d := by unfold Two Both at v ⊢; grind
    exact h.high z.symm (fun k => (z.two a b d).mp (test_two k) w)

end FracDenom.TwoBlock
