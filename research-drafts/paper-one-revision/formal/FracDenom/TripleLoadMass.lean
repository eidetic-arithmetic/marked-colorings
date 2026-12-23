/-
Exact double counts of the requirements and the actual coverage at each letter.
-/
import FracDenom.TripleLoadData

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


noncomputable def surplus (W : Finset V) (M : Finset I) (F : I → Finset (Finset V))
    (d : V → ℕ) (z : V) :=
  ∑ e ∈ atLetter (tri W) z, extra M F d e

theorem surplus_le (W : Finset V) (M : Finset I) (F : I → Finset (Finset V))
    (d : V → ℕ) (z : V) : surplus W M F d z ≤ slack W M F d :=
  sum_le_sum_of_subset (filter_subset ..)

theorem Load.total (p : Load W M F d) :
    (∑ i ∈ M, (F i).card) = W.card.choose 3 +
      (W.card-1).choose 2 * (∑ x ∈ W, d x) + slack W M F d := by
  have q := incidence (tri W) M (fun e i => e ∈ F i)
  have g (i) (k : i ∈ M) : (tri W).filter (fun e => e ∈ F i) = F i := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (p.full i k).sub]
  rw [sum_congr rfl (fun i k => congrArg Finset.card (g i k))] at q
  rw [← q,← total_need,slack,← sum_add_distrib]
  exact sum_congr rfl fun _ i => p.count i

theorem Load.used (p : Load W M F d) (x : V) :
    deg M F x = ∑ e ∈ atLetter (tri W) x, (occ M F e).card := by
  have q := incidence (atLetter (tri W) x) M (fun e i => e ∈ F i)
  have g (i) (k : i ∈ M) :
      (atLetter (tri W) x).filter (fun e => e ∈ F i) = atLetter (F i) x := by
    ext e
    simp only [mem_filter,at_iff]
    exact ⟨fun ⟨⟨_,l⟩,h⟩ => ⟨h,l⟩,fun ⟨h,l⟩ => ⟨⟨(p.full i k).sub h,l⟩,h⟩⟩
  rw [sum_congr rfl (fun i k => congrArg Finset.card (g i k))] at q
  exact q.symm

theorem freq_two (h : x ∈ W) (k : y ∈ W) (n : x ≠ y) :
    freq (atLetter (tri W) x) y = W.card-2 := by
  rw [freq,show atLetter (atLetter (tri W) x) y = above (tri W) {x,y} by
    ext; simp [insert_subset_iff,and_assoc],full_above (in_pair h k n)]

theorem count_point (h : x ∈ W) (d : V → ℕ) :
    (∑ e ∈ atLetter (tri W) x, need d e) + (W.card-2)*d x =
      (W.card-1).choose 2 * (1+d x) + (W.card-2)*(∑ y ∈ W, d y) := by
  have j : freq (atLetter (tri W) x) x = (W.card-1).choose 2 := by
    rw [← through_card (show EdgeGrid.Through (atLetter (tri W) x) x from
        fun _ g => (at_iff.mp g).2)]
    exact through_one h
  have k (y) (i : y ∈ W.erase x) :
      freq (atLetter (tri W) x) y * d y = (W.card-2)*d y := by
    rw [freq_two h (mem_erase.mp i).2 (Ne.symm (mem_erase.mp i).1)]
  rw [sum_need (W:=W) (show atLetter (tri W) x ⊆ tri W from filter_subset ..),
    ← add_sum_erase _ _ h,j,sum_congr rfl k,← mul_sum,← add_sum_erase _ d h]
  rw [show (atLetter (tri W) x).card = _ from through_one h]
  ring

theorem Load.point (p : Load W M F d) (h : x ∈ W) :
    deg M F x + (W.card-2)*d x =
      (W.card-1).choose 2 * (1+d x) + (W.card-2)*(∑ y ∈ W, d y) +
        surplus W M F d x := by
  rw [p.used,sum_congr rfl (fun _ i => p.count (at_iff.mp i).1),
    sum_add_distrib,add_right_comm,count_point h]
  rfl

end FracDenom.TripleLoad
