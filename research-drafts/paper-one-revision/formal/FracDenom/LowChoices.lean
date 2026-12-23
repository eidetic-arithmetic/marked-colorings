/-
Taking the maximum of unrelated price witnesses gives every
subset of the individual increments, at arbitrary prices.
-/
import FracDenom.LowDecide

open Finset
namespace FracDenom.Low
open Swing Interpolation

variable {f : ℕ → ℕ} {E : Finset ℕ}

def subsetPrice (f : ℕ → ℕ) (S : Finset ℕ) (s : ℕ) :=
  f s + if s ∈ S then 1 else 0

theorem subsets (h : Scalar f E) (S : Finset ℕ) (hs : S ⊆ E) :
    Price (subsetPrice f S) := by
  induction S using Finset.induction with
  | empty => simpa [show subsetPrice f ∅ = f by funext; simp [subsetPrice]] using h.1
  | insert t S ht ih =>
    have hu := ih (fun _ he => hs (mem_insert_of_mem he))
    convert hu.maximum (h.2 t (hs (mem_insert_self ..))) using 1
    funext s
    simp only [subsetPrice,bump,mem_insert]
    by_cases a : s = t
    · subst s; simp [ht]
    simp [a]

theorem all_subsets : Universal f E ↔
    3 ≤ f 1 ∧ ∀ S ⊆ E, Price (subsetPrice f S) := by
  rw [criterion]
  refine and_congr_right fun _ => ⟨subsets,fun h => ⟨?_,?_⟩⟩
  · simpa [show subsetPrice f ∅ = f by funext; simp [subsetPrice]] using h ∅ (empty_subset _)
  intro t ht
  rw [show bump f t = subsetPrice f {t} by funext; simp [bump,subsetPrice]]
  exact h _ (singleton_subset_iff.mpr ht)

end FracDenom.Low
