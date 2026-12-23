/-
Counting the abnormal rows and columns, allowing a specified charge in one line.
-/
import FracDenom.BlocksSquare

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}

def bad (A : I → Finset Ω) (r : ℕ) : Finset I :=
  univ.filter (fun i => (A i).card ≠ r)

omit [Fintype Ω] [DecidableEq I] [DecidableEq Ω] in
theorem bad_count {r : ℕ} {A : I → Finset Ω} (h : ∀ i, r ≤ (A i).card) :
    Fintype.card I * r + (bad A r).card ≤ ∑ i, (A i).card := by
  have hh : (∑ i : I, (r + if (A i).card ≠ r then 1 else 0)) ≤ ∑ i, (A i).card :=
    sum_le_sum fun i _ => by have := h i; split <;> omega
  rw [sum_add_distrib,sum_boole,sum_const,card_univ,smul_eq_mul,Nat.cast_id] at hh
  exact hh

omit [Fintype Ω] [DecidableEq Ω] in
theorem one_count {r : ℕ} {A : I → Finset Ω} (h : ∀ i, r ≤ (A i).card) (x : I) :
    Fintype.card I * r + ((A x).card-r) ≤ ∑ i, (A i).card := by
  have hh : (∑ i : I, (r + if i = x then (A x).card-r else 0)) ≤ ∑ i, (A i).card :=
    sum_le_sum fun i _ => by split <;> simp_all
  simpa [sum_add_distrib] using hh

omit [Fintype Ω] [DecidableEq I] [DecidableEq Ω] in
theorem normal {A : I → Finset Ω} {r : ℕ} {i : I} (h : i ∉ bad A r) :
    (A i).card = r := by simpa [bad] using h

variable (p : Square t d F)

omit [DecidableEq I] in
theorem Square.bad_total : (bad p.R p.r).card + (bad p.C p.b).card ≤ d := by
  have h := add_le_add (bad_count p.rows) (bad_count p.cols)
  rw [p.total,p.room.size,add_add_add_comm,← mul_add,p.split] at h
  omega

theorem Square.bad_left (j : I) :
    (bad p.R p.r).card + ((p.C j).card-p.b) ≤ d := by
  have h := add_le_add (bad_count p.rows) (one_count p.cols j)
  rw [p.total,p.room.size,add_add_add_comm,← mul_add,p.split] at h
  omega

omit [DecidableEq I] in
theorem Square.full {i j : I} (h : i ∉ bad p.R p.r) (k : j ∉ bad p.C p.b) :
    F i j = p.R i ∪ p.C j := by
  apply eq_of_subset_of_card_le (p.cover i j)
  rw [card_union_of_disjoint (p.apart i j),normal h,normal k,p.split,p.grid.size]

omit [DecidableEq I] in
theorem Square.enough (i : I) {j : I} (h : j ∉ bad p.C p.b) :
    p.r ≤ (p.R i ∩ F i j).card := by
  have hl : F i j ⊆ (p.R i ∩ F i j) ∪ p.C j := by
    intro x hx
    exact (mem_union.mp (p.cover i j hx)).elim (fun hr => mem_union_left _ (mem_inter.mpr ⟨hr,hx⟩))
      (mem_union_right _)
  have hu := (card_le_card hl).trans (card_union_le _ _)
  rw [p.grid.size,normal h] at hu
  have := p.split
  omega

end FracDenom.Blocks
