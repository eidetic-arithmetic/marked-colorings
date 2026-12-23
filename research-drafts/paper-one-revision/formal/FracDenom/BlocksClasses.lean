/-
A marking exists for every cube, including unused names.
-/
import FracDenom.BlocksMarking

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

omit [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω] in
theorem avoids {a : Ω} {i : I} (h : ¬ singleCoordinate W a i) :
    ∃ x y z, a ∈ W x y z ∧ i ≠ x := by
  unfold singleCoordinate at h
  push Not at h
  exact h

omit [DecidableEq I] [DecidableEq Ω] in
theorem classes (W : I → I → I → Finset Ω) : Nonempty (Marking W) := by
  classical
  choose f hf using place W
  let A (k : Key I) := univ.filter fun a => f a = k
  have h {k : Key I} (a : Ω) (ha : a ∈ A k) : located W a k :=
    (mem_filter.mp ha).2 ▸ hf a
  refine ⟨⟨fun i => A (.inl i),fun i => A (.inr (.inl i)),fun i => A (.inr (.inr (.inl i))),
    A (.inr (.inr (.inr ()))),?_,?_,?_,?_,?_⟩⟩
  · have hu := card_eq_sum_card_fiberwise (s := univ) (f := f) (t := univ) (fun _ _ => mem_univ _)
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type] at hu
    simp only [Fintype.sum_unique] at hu
    rw [add_assoc,add_assoc]
    exact hu.symm.trans card_univ
  · intro x y z a ha
    have he := hf a
    rcases hu : f a with i|i|i|i <;> rw [hu] at he
    · have hh : i = x := (show singleCoordinate W a i from he) x y z ha
      exact Or.inl (mem_filter.mpr ⟨mem_univ _,by rw [hu,hh]⟩)
    · have hh : i = y := (show singleCoordinate (cycle W) a i from he) y z x ha
      exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,by rw [hu,hh]⟩))
    · have hh : i = z := (show singleCoordinate (cycle (cycle W)) a i from he) z x y ha
      exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,by rw [hu,hh]⟩)))
    exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,hu⟩)))
  · exact ⟨fun _ => h,fun a ha i => avoids ((h a ha).1 i)⟩
  · exact ⟨fun _ => h,fun a ha i => avoids ((h a ha).2.1 i)⟩
  exact ⟨fun _ => h,fun a ha i => avoids ((h a ha).2.2 i)⟩

end FracDenom.Blocks
