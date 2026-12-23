/-
Two disjoint good transversals make every pair of good transversals freely mixable.
-/
import FracDenom.PanelsMix

open Finset
namespace FracDenom.Panels

open TwoBlock SwitchRows
open scoped Classical
variable {I X K V : Type} {κ : X → K} {m : K → ℕ} {k l : K}
variable {S T U W : Finset X} {R H : I → Finset X} {A B C D : I → X}
variable {i j r s o : I} {x y z : X}
variable {f : V → X} {e e' : Finset V} {P Q : I → V}
variable {Ω : Type} [Fintype I] [Fintype Ω]
variable {t n : ℕ} {L : Finset X → Finset Ω}
variable (p : Color I t κ m L) (q : Board κ m R)
variable (a : Path κ k R A) (b : Path κ k R B) (w : Apart A B)
include q a b w

omit q a b w [Fintype I] [Fintype Ω] in
theorem Path.mix (c : Path κ k R C) (d : Path κ k R D)
    (h : ∀ i, A i = C i ∨ A i = D i) : Path κ k R A := by
  constructor
  · intro i
    rcases h i with u|u
    · rw [u]; exact c.mem i
    rw [u]; exact d.mem i
  intro i
  rcases h i with u|u
  · rw [u,c.same]
  rw [u,d.same]

include p in
theorem rectangle {J : I → X} (l : score L R A ≤ n) (m' : score L R B ≤ n)
    (c : Path κ k R C) (d : Path κ k R D)
    (u : score L R C ≤ n) (v : score L R D ≤ n)
    (y : ∀ i, J i = C i ∨ J i = D i) : score L R J ≤ n := by
  let E := fun i => if D i = A i then B i else A i
  have t (i) : E i = A i ∨ E i = B i := by unfold E; split <;> simp
  have r : Apart D E := by
    intro i
    dsimp [E]
    split
    next z => rw [z]; exact w i
    next z => exact z
  have e := mix p q a b w l m' t
  let G := fun i => if C i = D i then E i else D i
  have h (i) : G i = D i ∨ G i = E i := by unfold G; split <;> simp
  have g := mix p q d (a.mix b t) r v e h
  have f : Apart C G := by
    intro i
    dsimp [G]
    split
    next z => rw [z]; exact r i
    next z => exact z
  refine mix p q c (d.mix (a.mix b t) h) f u g (fun i => ?_)
  have := y i
  unfold G
  split <;> grind

end FracDenom.Panels
