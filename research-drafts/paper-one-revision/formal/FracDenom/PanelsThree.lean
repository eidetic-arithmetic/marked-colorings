/-
A configuration with two low paths and one high path, and how to read it under permutations.
-/
import FracDenom.PanelsCartesian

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

structure Three (κ : X → K) (k : K) (m : K → ℕ) (L : Finset X → Finset Ω) (n : ℕ)
    (R : I → Finset X) (A B C : I → X) : Prop where
  board : Board κ m R
  first : Path κ k R A
  second : Path κ k R B
  third : Path κ k R C
  ab : Apart A B
  ac : Apart A C
  bc : Apart B C
  u : score L R A = n
  v : score L R B = n
  w : n < score L R C

theorem Three.symm (q : Three κ k m L n R A B C) : Three κ k m L n R B A C :=
  ⟨q.board,q.second,q.first,q.third,q.ab.symm,q.bc,q.ac,q.v,q.u,q.w⟩

theorem Three.switch (q : Three κ k m L n R A B C) (p : Color I t κ m L) (i j : I) :
    score L R (changeAt A C {i,j}) ≤ n ↔
      score L R (changeAt A C {i}) ≤ n ∧ score L R (changeAt A C {j}) ≤ n :=
  two_switch p q.board q.first q.second q.ab q.u.le q.v.le q.third i j

theorem Three.agree (q : Three κ k m L n R A B C) (p : Color I t κ m L) (i : I) :
    score L R (changeAt A C {i}) ≤ n ↔ score L R (changeAt B C {i}) ≤ n :=
  same_switch p q.board q.first q.second q.ab q.u.le q.v.le q.third i

variable {σ τ : Equiv.Perm I}

theorem read_order (d : Slot κ m H (letters A C)) (L : Finset X → Finset Ω)
    (a : Path κ k R (A ∘ σ)) (c : Path κ k R (C ∘ τ))
    (e : rest R (A ∘ σ) (C ∘ τ) = H) (S : Finset I) :
    value (subarray L H (letters A C))
        (changeAt (left I ∘ σ) (right I ∘ τ) S) (changeAt (right I ∘ τ) (left I ∘ σ) S) =
      score L R (changeAt (A ∘ σ) (C ∘ τ) S) := by
  rw [d.read_switched L ((split I).permute σ τ)]
  change score L (fill H (A ∘ σ) (C ∘ τ)) (changeAt (A ∘ σ) (C ∘ τ) S) = _
  rw [← e,fill_restore a c]

end FracDenom.Panels
