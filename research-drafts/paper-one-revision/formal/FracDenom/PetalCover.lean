/-
A common neighbor bounds the union of two lists. If that union
fills the available region, it contains the third list and gives
a sum inequality without fixing either summand.
-/
import FracDenom.PetalFill

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m : ℕ} {A U V E : State Ω k}

theorem across (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (uv : meet U V ≤ m) (ea : apart E A) (eu : apart E U) (ev : apart E V) :
    3*m ≤ meet A U + meet A V := by
  have h := inside hn hk eu ev ea uv
  have a := union_count A.val U.val V.val
  rw [inter_eq_left.mpr h,A.property] at a
  unfold meet
  omega

theorem across_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (A U : State Ω k) (ha : m ≤ meet A U ∧ meet A U ≤ 2*m) :
    ∃ V E, meet U V = m ∧ apart E A ∧ apart E U ∧ apart E V ∧
      meet A U + meet A V = 3*m := by
  have e := card_sdiff_add_card_inter A.val U.val
  have f := card_sdiff_add_card_inter U.val A.val
  rw [A.property] at e
  rw [U.property,inter_comm] at f
  have g := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ U.val))
  rw [card_univ] at g
  have h := card_union_add_card_inter A.val U.val
  rw [A.property,U.property] at h
  unfold meet at ha
  obtain ⟨R,hr,er⟩ := exists_subset_card_eq (show m ≤ (U.val \ A.val).card by omega)
  obtain ⟨S,hs,es⟩ := exists_subset_card_eq
    (show (A.val ∩ U.val).card-m ≤ (univ \ (A.val ∪ U.val)).card by omega)
  have t : Parts A.val U.val ∅ (A.val \ U.val) R S :=
    ⟨empty_subset _,Subset.refl _,hr,fun _ j => (mem_sdiff.mp (hs j)).2⟩
  obtain ⟨c,ca,cu,_⟩ := t.tally
  rw [card_empty] at c ca cu
  let V : State Ω k := ⟨_,show (pack ∅ (A.val \ U.val) R S).card = k by omega⟩
  have uv : meet U V = m := by rw [meet_comm]; exact cu.trans (by omega)
  obtain ⟨E,eu,ev,he⟩ := opposite hn hk _ _ uv
  have av : A.val ⊆ U.val ∪ V.val := by
    intro o i
    by_cases q : o ∈ U.val
    · exact mem_union_left _ q
    exact mem_union_right _ (show o ∈ pack ∅ (A.val \ U.val) R S by simp [pack,i,q])
  refine ⟨V,E,uv,(disjoint_union_right.mpr ⟨eu,ev⟩).mono_right av,eu,ev,?_⟩
  rw [meet_comm A V]
  unfold meet
  rw [show V.val = pack ∅ (A.val \ U.val) R S from rfl,ca]
  omega

end FracDenom.Petal
