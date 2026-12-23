/-
A row frame and two transversals in one alphabet.
-/
import FracDenom.PanelsCount

open Finset
namespace FracDenom.Panels

open TwoBlock SwitchRows
open scoped Classical
variable {I X K V : Type} {κ : X → K} {m : K → ℕ} {k l : K}
variable {S T U W : Finset X} {R H : I → Finset X} {A B C D : I → X}
variable {i j r s o : I} {x y z : X}

structure Board (κ : X → K) (m : K → ℕ) (R : I → Finset X) : Prop where
  panel : ∀ r, Panel κ m (R r)
  apart : ∀ ⦃r s⦄, r ≠ s → Disjoint (R r) (R s)

structure Path (κ : X → K) (k : K) (R : I → Finset X) (A : I → X) : Prop where
  mem : ∀ i, A i ∈ R i
  same : ∀ i, κ (A i) = k

def Apart (A B : I → X) := ∀ i, A i ≠ B i

theorem Apart.symm (h : Apart A B) : Apart B A := fun i => (h i).symm

theorem Path.change (a : Path κ k R A) (b : Path κ k R B) (S : Finset I) :
    Path κ k R (changeAt A B S) := by
  constructor
  · intro i
    by_cases d : i ∈ S
    · rw [change_yes _ _ d]
      exact b.mem _
    rw [change_no _ _ d]
    exact a.mem _
  intro i
  by_cases d : i ∈ S
  · rw [change_yes _ _ d,b.same]
  rw [change_no _ _ d,a.same]

theorem Board.unique (p : Board κ m R) (a : x ∈ R i) (b : x ∈ R j) : i = j :=
  by_contra fun n => disjoint_left.mp (p.apart n) a b

theorem Board.inj (p : Board κ m R) (a : Path κ k R A) : Function.Injective A :=
  fun i j h => p.unique (a.mem i) (h.symm ▸ a.mem j)

theorem Board.gap (p : Board κ m R) (a : Path κ k R A) (b : Path κ l R B)
    (w : Apart A B) (i j : I) : A i ≠ B j := by
  intro h
  have u := p.unique (a.mem i) (show A i ∈ R j by rw [h]; exact b.mem _)
  subst j
  exact w i h

abbrev PairIndex (I : Type) := I ⊕ I

def left (I : Type) : I → PairIndex I := Sum.inl
def right (I : Type) : I → PairIndex I := Sum.inr

theorem split (I : Type) : Split (left I) (right I) := by
  refine ⟨Sum.inl_injective,Sum.inr_injective,fun _ _ => by simp [left,right],?_⟩
  rintro (i|j)
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨j,rfl⟩

noncomputable def letters (A B : I → X) : PairIndex I → X := Sum.elim A B

@[simp] theorem left_letter (A B : I → X) (i : I) : letters A B (left I i) = A i := rfl
@[simp] theorem right_letter (A B : I → X) (i : I) : letters A B (right I i) = B i := rfl

theorem letter_key (a : Path κ k R A) (b : Path κ k R B) : ∀ i, κ (letters A B i) = k
  | .inl i => a.same i
  | .inr i => b.same i

theorem Board.inject (p : Board κ m R) (a : Path κ k R A) (b : Path κ k R B) (w : Apart A B) :
    Function.Injective (letters A B) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (p.inj a h)
  · exact (p.gap a b w i j h).elim
  · exact (p.gap a b w j i h.symm).elim
  exact congrArg Sum.inr (p.inj b h)

end FracDenom.Panels
