/-
In a rectangular array each output name is assigned to one row or one column.
-/
import FracDenom.MedianSample

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω I J : Type} [DecidableEq Ω] {t c : ℕ} {F : I → J → Finset Ω}
    {A : I → Finset Ω} {B : J → Finset Ω}

structure Grid (t : ℕ) (F : I → J → Finset Ω) : Prop where
  size : ∀ i j, (F i j).card = t
  apart : ∀ {i k j l}, i ≠ k → j ≠ l → Disjoint (F i j) (F k l)

omit [DecidableEq Ω] in
theorem Grid.assign [Nonempty I] (h : Grid t F) (a : Ω) :
    ∃ w : I ⊕ J, ∀ i j, a ∈ F i j → w = .inl i ∨ w = .inr j := by
  classical
  by_cases hr : ∃ i, ∀ k j, a ∈ F k j → i = k
  · obtain ⟨i,hi⟩ := hr
    exact ⟨.inl i,fun k j e => Or.inl (congrArg Sum.inl (hi k j e))⟩
  push Not at hr
  obtain ⟨i,j,ha,-⟩ := hr (Classical.arbitrary I)
  obtain ⟨k,l,hb,he⟩ := hr i
  have hu : j = l := by_contra fun e => disjoint_left.mp (h.apart he e) ha hb
  subst l
  refine ⟨.inr j,?_⟩
  intro u v hv
  by_cases hz : i = u
  · subst u
    exact Or.inr (congrArg Sum.inr (by_contra fun e => disjoint_left.mp (h.apart he.symm e) hb hv))
  exact Or.inr (congrArg Sum.inr (by_contra fun e => disjoint_left.mp (h.apart hz e) ha hv))

structure Charges [Fintype I] [Fintype J] [Fintype Ω]
    (F : I → J → Finset Ω) (A : I → Finset Ω) (B : J → Finset Ω) : Prop where
  cover : ∀ i j, F i j ⊆ A i ∪ B j
  apart : ∀ i j, Disjoint (A i) (B j)
  distinct : ∀ {j l}, j ≠ l → Disjoint (B j) (B l)
  total : (∑ i, (A i).card) + ∑ j, (B j).card = Fintype.card Ω

variable [Fintype I] [Fintype J] [Fintype Ω]

theorem Grid.charges [Nonempty I] (h : Grid t F) : ∃ A B, Charges F A B := by
  classical
  choose w hw using h.assign
  let C (v : I ⊕ J) := univ.filter (fun a => w a = v)
  refine ⟨fun i => C (.inl i),fun j => C (.inr j),?_,?_,?_,?_⟩
  · intro i j a ha
    simpa [C] using hw a i j ha
  · intro i j
    exact disjoint_left.mpr fun a ha hb => by
      have := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
      contradiction
  · intro j l he
    exact disjoint_left.mpr fun a ha hb =>
      he (Sum.inr.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  have hu := card_eq_sum_card_fiberwise (s := univ) (f := w) (t := univ) (fun _ _ => mem_univ _)
  rw [Fintype.sum_sum_type] at hu
  exact hu.symm.trans (card_univ)

end FracDenom.Median
