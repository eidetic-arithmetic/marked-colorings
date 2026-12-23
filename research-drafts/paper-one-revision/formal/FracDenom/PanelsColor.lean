/-
A product coloring restricted to any two transversals from the same factor.
-/
import FracDenom.PanelsFaces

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

structure Color (I : Type) [Fintype I] (t : ℕ) (κ : X → K) (m : K → ℕ)
    (L : Finset X → Finset Ω) : Prop where
  size : 3 ≤ Fintype.card I
  names : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I
  lists : ∀ ⦃S⦄, Panel κ m S → (L S).card = t
  apart : ∀ ⦃S T⦄, Panel κ m S → Panel κ m T → Disjoint S T → Disjoint (L S) (L T)

noncomputable def score (L : Finset X → Finset Ω) (R : I → Finset X) (A : I → X) :=
  Witness.axis (fun i j => L (replaceAt R A i j))

noncomputable def subarray (L : Finset X → Finset Ω) (H : I → Finset X) (f : V → X)
    (j : I) (e : Finset V) := L (place H f j e)

theorem Color.array [Fintype V] (p : Color I t κ m L) (u : Slot κ m H f)
    (h : Fintype.card V = 2*Fintype.card I) : EdgeGrid.Array t (subarray L H f) :=
  ⟨p.size,h,p.names,fun j e he => p.lists (u.panel j e he),
    fun i j e f he hf n d => p.apart (u.panel i e he) (u.panel j f hf) (u.disjoint n d)⟩

theorem Slot.read (p : Slot κ m H f) (L : Finset X → Finset Ω) (g : Split P Q) :
    value (subarray L H f) P Q =
      score L (fill H (f ∘ P) (f ∘ Q)) (f ∘ P) := by
  unfold value score
  congr 1
  funext i j
  rw [p.replaceAt_eq g]
  rfl

theorem Slot.read_switched (p : Slot κ m H f) (L : Finset X → Finset Ω)
    (g : Split P Q) (Z : Finset I) :
    value (subarray L H f) (changeAt P Q Z) (changeAt Q P Z) =
      score L (fill H (f ∘ P) (f ∘ Q)) (changeAt (f ∘ P) (f ∘ Q) Z) := by
  rw [p.read L (changed g Z),map_change,map_change,fill_change]

noncomputable def pairArray (L : Finset X → Finset Ω) (R : I → Finset X) (A B : I → X) :=
  subarray L (rest R A B) (letters A B)

theorem pair_card (I : Type) [Fintype I] : Fintype.card (PairIndex I) = 2*Fintype.card I := by
  unfold PairIndex
  rw [Fintype.card_sum,two_mul]

theorem Color.pair (p : Color I t κ m L) (q : Board κ m R) (a : Path κ k R A)
    (b : Path κ k R B) (w : Apart A B) :
    EdgeGrid.Array t (pairArray L R A B) := p.array (q.slot a b w) (pair_card I)

end FracDenom.Panels
