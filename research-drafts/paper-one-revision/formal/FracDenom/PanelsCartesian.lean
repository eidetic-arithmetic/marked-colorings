/-
The full Cartesian product of usable letters at a weight threshold.
-/
import FracDenom.PanelsRectangle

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
variable (lo : score L R A ≤ n) (lo' : score L R B ≤ n)
include p lo lo'

def Usable (κ : X → K) (k : K) (L : Finset X → Finset Ω) (R : I → Finset X)
    (n : ℕ) (i : I) (x : X) :=
  ∃ C, Path κ k R C ∧ score L R C ≤ n ∧ C i = x

theorem patch (c : Path κ k R C) (Z : Finset I) :
    score L R (changeAt A C Z) ≤ n ↔
      ∀ i ∈ Z, Usable κ k L R n i (C i) := by
  constructor
  · exact fun h i hi => ⟨_,a.change c Z,h,change_yes A C hi⟩
  induction Z using Finset.induction with
  | empty =>
    have e : changeAt A C ∅ = A := funext fun i => by simp
    exact fun _ => e.symm ▸ lo
  | @insert i Z _ ih =>
    intro h
    have v := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨D,d,t,u⟩ := h i (mem_insert_self ..)
    refine rectangle p q a b w lo lo' (a.change c Z) d v t fun j => ?_
    by_cases z : j = i
    · exact .inr (by subst j; simp [u])
    exact .inl (by simp [changeAt,z])

theorem cartesian (c : Path κ k R C) :
    score L R C ≤ n ↔ ∀ i, Usable κ k L R n i (C i) := by
  have e : changeAt A C univ = C := funext fun i => by simp
  simpa only [e,mem_univ,forall_true_left] using patch p q a b w lo lo' c univ

theorem two_switch (c : Path κ k R C) (i j : I) :
    score L R (changeAt A C {i,j}) ≤ n ↔
      score L R (changeAt A C {i}) ≤ n ∧ score L R (changeAt A C {j}) ≤ n := by
  simp [patch p q a b w lo lo' c]

theorem same_switch (c : Path κ k R C) (i : I) :
    score L R (changeAt A C {i}) ≤ n ↔ score L R (changeAt B C {i}) ≤ n := by
  rw [patch p q a b w lo lo' c,patch p q b a w.symm lo' lo c]

end FracDenom.Panels
