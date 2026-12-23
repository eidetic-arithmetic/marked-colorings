/-
Three equations on intersections give a copy of a distance
on each side. The shared block is retained by the fourth list.
-/
import FracDenom.TwinEqual

open Finset
namespace FracDenom.Twin
open Balance Halves Excess Petal Exchange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {A B C : State Ω k}

def duplicate := node (same true) (same true).swap (same true)

theorem duplicate_rule : Sketch duplicate 34 :=
  (same_rule true).node (same_rule true).swap (same_rule true)

theorem duplicate_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : duplicate.holds false m A B C) :
    gap A B = gap A C ∧ gap A B = gap C B := by
  obtain ⟨H,h,f,t⟩ := p
  have x := same_le hn hk h
  have y := same_le hn hk t
  have z := same_le hn hk f
  have e (i : Ω) :
      (i ∈ A.val ∩ B.val ↔ i ∈ A.val ∩ C.val) ∧
      (i ∈ A.val ∩ B.val ↔ i ∈ C.val ∩ B.val) := by
    have a := Finset.ext_iff.mp x i
    have b := Finset.ext_iff.mp y i
    have c := Finset.ext_iff.mp z i
    simp only [mem_inter] at a b c ⊢
    tauto
  have g : A.val ∩ B.val = A.val ∩ C.val := Finset.ext fun i => (e i).1
  have l : A.val ∩ B.val = C.val ∩ B.val := Finset.ext fun i => (e i).2
  simp only [gap,meet,← g,← l,and_self]

theorem duplicate_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (A C : State Ω k) (g : 2*gap A C ≤ k) :
    ∃ B, duplicate.holds true m A B C ∧ gap A B = gap A C ∧ gap C B = gap A C := by
  let R := univ \ (A.val ∪ C.val)
  let U := A.val ∩ C.val
  let a := gap A C
  have t : U.card + a = k := by
    have := meet_le A C
    change meet A C + gap A C = k
    unfold gap; omega
  have o : 2*a ≤ R.card := by
    have v := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ C.val))
    rw [card_univ] at v
    have h := card_union_add_card_inter A.val C.val
    rw [A.property,C.property] at h
    unfold R U a at *
    omega
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq (show a ≤ R.card by omega)
  obtain ⟨Q,hq,eq⟩ := exists_subset_card_eq
    (show a ≤ (R \ P).card by have := card_sdiff_add_card_eq_card hp; omega)
  have p := disjoint_union_left.mp (diff_left hp)
  have q := disjoint_union_left.mp (diff_left (hq.trans sdiff_subset))
  have pq := diff_left hq
  have au : U ⊆ A.val := inter_subset_left
  have cu : U ⊆ C.val := inter_subset_right
  have up := p.1.mono_left au
  have uq := q.1.mono_left au
  let B : State Ω k := ⟨U ∪ P,by rw [card_union_of_disjoint up,ep,t]⟩
  let H : State Ω k := ⟨U ∪ Q,by rw [card_union_of_disjoint uq,eq,t]⟩
  have ab : A.val ∩ B.val = U := by
    change A.val ∩ (U ∪ P) = U
    rw [inter_union_distrib_left,inter_eq_right.mpr au,disjoint_iff_inter_eq_empty.mp p.1,union_empty]
  have cb : C.val ∩ B.val = U := by
    change C.val ∩ (U ∪ P) = U
    rw [inter_union_distrib_left,inter_eq_right.mpr cu,disjoint_iff_inter_eq_empty.mp p.2,union_empty]
  have ah : A.val ∩ H.val = U := by
    change A.val ∩ (U ∪ Q) = U
    rw [inter_union_distrib_left,inter_eq_right.mpr au,disjoint_iff_inter_eq_empty.mp q.1,union_empty]
  have ch : C.val ∩ H.val = U := by
    change C.val ∩ (U ∪ Q) = U
    rw [inter_union_distrib_left,inter_eq_right.mpr cu,disjoint_iff_inter_eq_empty.mp q.2,union_empty]
  have bh : B.val ∩ H.val = U := by
    change (U ∪ P) ∩ (U ∪ Q) = U
    rw [← union_inter_distrib_left,disjoint_iff_inter_eq_empty.mp pq,union_empty]
  have r : gap A B = gap A C := by rw [gap,meet,ab]; rfl
  have s : gap C B = gap A C := by rw [gap,meet,cb]; rfl
  refine ⟨B,⟨H,inner_fill hn hk (ab.trans ah.symm) (by omega),?_,?_⟩,r,s⟩
  · refine inner_fill hn hk ?_ (by rw [gap_comm]; omega)
    rw [inter_comm C.val A.val,ch]
  refine inner_fill hn hk ?_ (by rw [gap_comm]; omega)
  rw [inter_comm B.val C.val,cb,bh]

end FracDenom.Twin
