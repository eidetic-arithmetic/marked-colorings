/-
A proper nonempty set requests the current letter. The full set requests a fixed pair.
-/
import FracDenom.ControllerLetters

open Finset SimpleGraph
namespace FracDenom.Controller

open Witness Merger
open scoped Classical
variable {X I : Type}
variable {M : Marks X I} {U : Finset X}
variable {x y : X} {v w : X → I} {i j k : I} {f : Frame X I}


noncomputable def supply (M : Marks X I) (u v i : I) (A : Finset M.src) : Finset I :=
  if A = ∅ then ∅ else if A = univ then {u,v} else {i}

variable {A B : Finset M.src} {u z : I}

theorem supply_size (h : 2 ≤ M.src.card) (d : u ≠ z) (i : I) (A : Finset M.src) :
    min (M.src.card-2) (A.card-1) + (supply M u z i A).card = A.card := by
  unfold supply
  split
  next e => simp [e]
  next e =>
    split
    next a => simp [a,d]; omega
    next a =>
      have r := card_lt_card (ssubset_univ_iff.mpr a)
      rw [card_univ,Fintype.card_coe] at r
      have l := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      rw [card_singleton]
      omega

theorem supply_empty (h : A=∅) (u z i : I) : supply M u z i A = ∅ := by simp [supply,h]

theorem supply_safe (u z : I) (d : i ≠ j) (e : Disjoint A B) :
    Disjoint (supply M u z i A) (supply M u z j B) := by
  by_cases ha : A = ∅
  · simp [supply_empty ha]
  by_cases hb : B = ∅
  · simp [supply_empty hb]
  have sa : A ≠ univ := by
    intro h
    obtain ⟨a,l⟩ := nonempty_iff_ne_empty.mpr hb
    exact disjoint_left.mp e (h.symm ▸ mem_univ a) l
  have sb : B ≠ univ := by
    intro h
    obtain ⟨a,l⟩ := nonempty_iff_ne_empty.mpr ha
    exact disjoint_left.mp e l (h.symm ▸ mem_univ a)
  simp only [supply,ha,hb,sa,sb,↓reduceIte]
  simp [d]

theorem supply_only (h : A.Nonempty) (e : Disjoint A B) (b : B.Nonempty)
    (u z i : I) : supply M u z i A = {i} := by
  obtain ⟨y,hy⟩ := b
  have ha : A ≠ univ := fun a => disjoint_left.mp e (a.symm ▸ mem_univ y) hy
  simp only [supply,h.ne_empty,ha,↓reduceIte]

end FracDenom.Controller
