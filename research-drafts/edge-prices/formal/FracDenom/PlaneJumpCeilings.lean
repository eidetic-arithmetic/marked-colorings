/-
The three successive upper bounds and their finite obstructions.
-/
import FracDenom.PlaneJumpSmall

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}

variable [Fintype V] [DecidableEq V]


omit [DecidableEq V] in
theorem three (h : Ends G a b F) (k : Independent G a b)
    (d : ((G ⊔ edge a b).neighborSet a).ncard ≤ 4 ∨
      ((G ⊔ edge a b).neighborSet b).ncard ≤ 4) :
    Block G a b 3 := by
  obtain ⟨f,p⟩ := project h k
  by_contra t
  obtain ⟨_,_⟩ := degrees p t
  omega

omit [DecidableEq V] [Fintype V] in
theorem second (h : Ends G a b F) (t : ∀ v, ¬ (G.Adj a v ∧ G.Adj b v)) :
    Block G a b 2 := by
  obtain ⟨_,p⟩ := project h (fun x _ u v => (t x ⟨u,v⟩).elim)
  exact two p t

theorem Block.estimate (u : Block G a b q) (h : 0 < q) :
    fracChromaticNumber (G ⊔ edge a b) ≤ (4*q-1:ℝ)/q := by
  have v := HasFold.ratio u h
  simpa [Nat.cast_sub (show 1 ≤ 4*q by omega)] using v

theorem limits (h : Ends G a b F) (k : Independent G a b) :
    fracChromaticNumber (G ⊔ edge a b) ≤ 15/4 ∧
    (11/3 < fracChromaticNumber (G ⊔ edge a b) →
      9 ≤ Fintype.card V ∧ 20 ≤ (G ⊔ edge a b).edgeSet.ncard ∧
      5 ≤ ((G ⊔ edge a b).neighborSet a).ncard ∧ 5 ≤ ((G ⊔ edge a b).neighborSet b).ncard) ∧
    (7/2 < fracChromaticNumber (G ⊔ edge a b) → 8 ≤ Fintype.card V) := by
  obtain ⟨f,p⟩ := project h k
  refine ⟨by convert (four h k).estimate (by decide) using 1; norm_num,?_,?_⟩
  · intro t
    have l : ¬ Block G a b 3 := by
      intro w
      have u := w.estimate (by decide)
      norm_num at u
      linarith
    exact ⟨nine_needed h k l,count_edges p l,degrees p l⟩
  intro t
  apply eight_needed p
  intro w
  have u := w.estimate (by decide)
  norm_num at u
  linarith

end FracDenom.PlaneJump
