/-
Full charges and two different rows minimizing their assigned counts.
-/
import FracDenom.MajorityLaw

open Finset SimpleGraph
namespace FracDenom.Witness


open Majority Median Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {G : I → I → Finset Ω}
variable {t b r : ℕ}


theorem supplied (p : Grid t G) (hc : 3 ≤ Fintype.card I) :
    ∃ R C, Charges G R C ∧ ∀ ⦃i j : I⦄, i ≠ j → Disjoint (R i) (R j) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  choose w hw using p.assign
  let A (v : I ⊕ I) := univ.filter (fun a => w a = v)
  have d {x y : I ⊕ I} (h : x ≠ y) : Disjoint (A x) (A y) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  refine ⟨fun i => A (.inl i),fun i => A (.inr i),⟨?_,fun i j => d (by simp),
    fun h => d (mt Sum.inr.inj h),?_⟩,fun _ _ h => d (mt Sum.inl.inj h)⟩
  · intro i j a ha
    simpa [A] using hw a i j ha
  have hu := card_eq_sum_card_fiberwise (s := univ) (f := w) (t := univ) (fun _ _ => mem_univ _)
  rw [Fintype.sum_sum_type] at hu
  exact hu.symm.trans card_univ

omit [Fintype Ω] in
theorem two_rows {P : I → ℕ} (h : Minimum P r)
    (d : mass (rem P r) + 2 ≤ Fintype.card I) (i : I) : ∃ j, i ≠ j ∧ P j = r := by
  by_contra! e
  have low := sum_le_sum (s := (univ : Finset I).erase i) (f := fun _ => 1) (g := rem P r)
    (by
      intro j hj
      have hne := (mem_erase.mp hj).1.symm
      have := e j hne
      have := h.low j
      unfold rem
      omega)
  have sub := sum_le_sum_of_subset_of_nonneg (f:=rem P r) (erase_subset i univ)
    (by intros; exact Nat.zero_le _)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] at low
  unfold mass at d
  omega

end FracDenom.Witness
