/-
At most one unit of column weight in total can be missing from the first-coordinate classes.
-/
import FracDenom.BlocksIncidences

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

theorem column_bound {C P z k : ℕ} (hz : z ≤ C) (hk : C+3 ≤ k+z)
    (he : k*z ≤ 2*C+(k-2)*P) : z ≤ P+1 := by
  by_contra! h
  have ha := Nat.mul_le_mul_left (k-2) (show P+2 ≤ z by omega)
  rw [mul_add,Nat.sub_mul k 2 z] at ha
  omega

theorem Square.normal_count (q : Square t d F) :
    (∑ j, (q.C j).card) + 3 ≤ ((bad q.R q.r)ᶜ).card + Fintype.card I*q.b := by
  have hh := bad_count q.rows
  have hw := q.room.wide
  have ht := q.total
  rw [q.room.size] at ht
  have ht' := congrArg (Fintype.card I * ·) q.split
  simp only [mul_add] at ht'
  rw [card_compl]
  omega

theorem Cube.column_total (p : Cube t d W) (m : Marking W) :
    Fintype.card I * p.face.b ≤ (∑ i, (m.P i).card) + 1 := by
  let J := (bad p.face.R p.face.r)ᶜ
  have hx : Fintype.card I * p.face.b ≤ ∑ i, (p.face.C i).card := by
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => p.face.cols i)
  apply column_bound hx p.face.normal_count
  have hh (i : I) :
      J.card*p.face.b ≤ 2*(p.face.C i).card + (J.card-2)*(m.P i).card :=
    occurrences (V := fun j => W i j j)
      (fun _ hj => p.face.turn.enough i (mem_compl.mp hj))
      (fun a ha => p.twice m i a ha J)
  have he := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,mul_left_comm] at he
  exact he

theorem Cube.column_all (p : Cube t d W) (m : Marking W) (h : m.M.card = 0) :
    Fintype.card I * p.face.b ≤ ∑ i, (m.P i).card := by
  have hx (i : I) : p.face.b ≤ (m.P i).card := by
    apply p.face.turn.often i ∅ (by simp)
    intro j _ k _ hne a hj hk
    rcases m.seen i j j a hj with hu|hu|hu|hu
    · exact hu
    · exact (hne (m.second.1 j a hu k k i hk)).elim
    · exact (hne (m.third.1 j a hu k i k hk)).elim
    exact (Nat.ne_of_gt (card_pos.mpr ⟨a,hu⟩) h).elim
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hx i)

end FracDenom.Blocks
