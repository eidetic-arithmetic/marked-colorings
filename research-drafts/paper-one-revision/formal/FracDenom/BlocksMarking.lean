/-
Separate names supported on a single coordinate from all remaining names.
-/
import FracDenom.BlocksCube

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

def Pins (W : I → I → I → Finset Ω) (P : I → Finset Ω) (M : Finset Ω) : Prop :=
  (∀ i, ∀ a ∈ P i, ∀ x y z, a ∈ W x y z → i = x) ∧
  (∀ a ∈ M, ∀ i, ∃ x y z, a ∈ W x y z ∧ i ≠ x)

def cycle (W : I → I → I → Finset Ω) := fun x y z => W z x y

structure Marking (W : I → I → I → Finset Ω) where
  P : I → Finset Ω
  Q : I → Finset Ω
  R : I → Finset Ω
  M : Finset Ω
  total : (∑ i, (P i).card) + (∑ i, (Q i).card) + (∑ i, (R i).card) + M.card =
    Fintype.card Ω
  seen : ∀ x y z, ∀ a ∈ W x y z, a ∈ P x ∨ a ∈ Q y ∨ a ∈ R z ∨ a ∈ M
  first : Pins W P M
  second : Pins (cycle W) Q M
  third : Pins (cycle (cycle W)) R M

def Marking.rot (m : Marking W) : Marking (cycle W) where
  P := m.Q
  Q := m.R
  R := m.P
  M := m.M
  total := by rw [← m.total]; omega
  seen x y z a h := by
    have := m.seen z x y a h
    tauto
  first := m.second
  second := m.third
  third := m.first

def singleCoordinate (W : I → I → I → Finset Ω) (a : Ω) (i : I) :=
  ∀ x y z, a ∈ W x y z → i = x

abbrev Key (I : Type) := I ⊕ I ⊕ I ⊕ Unit

def located (W : I → I → I → Finset Ω) (a : Ω) : Key I → Prop
  | .inl i => singleCoordinate W a i
  | .inr (.inl i) => singleCoordinate (cycle W) a i
  | .inr (.inr (.inl i)) => singleCoordinate (cycle (cycle W)) a i
  | .inr (.inr (.inr _)) => (∀ i, ¬ singleCoordinate W a i) ∧
    (∀ i, ¬ singleCoordinate (cycle W) a i) ∧ ∀ i, ¬ singleCoordinate (cycle (cycle W)) a i

omit [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω] in
theorem place (W : I → I → I → Finset Ω) (a : Ω) : ∃ k, located W a k := by
  by_cases h : ∃ i, singleCoordinate W a i
  · exact ⟨.inl h.choose,h.choose_spec⟩
  by_cases k : ∃ i, singleCoordinate (cycle W) a i
  · exact ⟨.inr (.inl k.choose),k.choose_spec⟩
  by_cases j : ∃ i, singleCoordinate (cycle (cycle W)) a i
  · exact ⟨.inr (.inr (.inl j.choose)),j.choose_spec⟩
  exact ⟨.inr (.inr (.inr ())),not_exists.mp h,not_exists.mp k,not_exists.mp j⟩

end FracDenom.Blocks
