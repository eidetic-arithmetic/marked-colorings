/-
Taking any mixture of two disjoint transversals preserves an upper threshold.
-/
import FracDenom.PanelsColor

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

theorem first (L : Finset X → Finset Ω) :
    value (pairArray L R A B) (left I) (right I) = score L R A := by
  rw [pairArray,(q.slot a b w).read L (split I),read_left,read_right,fill_restore a b]

theorem second (L : Finset X → Finset Ω) :
    value (pairArray L R A B) (right I) (left I) = score L R B := by
  rw [pairArray,(q.slot a b w).read L (split I).symm,read_left,read_right,fill_swap,fill_restore a b]

theorem changed_score (L : Finset X → Finset Ω) (Z : Finset I) :
    value (pairArray L R A B) (changeAt (left I) (right I) Z) (changeAt (right I) (left I) Z) =
      score L R (changeAt A B Z) := by
  rw [pairArray,(q.slot a b w).read_switched L (split I),read_left,read_right,fill_restore a b]

include p in
theorem compare : score L R A ≤ score L R B + 1 := by
  rw [← first q a b w L,← second q a b w L]
  exact interval (p.pair q a b w) (split I)

include p in
theorem mixture (Z : Finset I) :
    score L R (changeAt A B Z) ≤ max (score L R A) (score L R B) := by
  have u := peak (p.pair q a b w) (split I) (changed (split I) Z)
  rw [first q a b w,second q a b w,changed_score q a b w] at u
  rw [u]
  exact le_max_left _ _

include p in
theorem mix (u : score L R A ≤ n) (v : score L R B ≤ n)
    (y : ∀ i, C i = A i ∨ C i = B i) : score L R C ≤ n := by
  let Z := univ.filter fun i => C i = B i
  have h : C = changeAt A B Z := by
    funext i
    by_cases h : C i = B i
    · simp [changeAt,Z,h]
    simpa [changeAt,Z,h] using (y i).resolve_right h
  rw [h]
  exact (mixture p q a b w Z).trans (max_le u v)

end FracDenom.Panels
