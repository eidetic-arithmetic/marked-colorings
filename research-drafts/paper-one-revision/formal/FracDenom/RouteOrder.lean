/-
Equality in the triangle inequality for lists. It is equivalent
to agreeing with one of the ends on each symbol.
-/
import FracDenom.QuotaGate

open Finset
namespace FracDenom.Exchange
open Excess Halves Balance Petal

variable {Ω : Type} [DecidableEq Ω] {k a b : ℕ} {A B C : State Ω k}

def gap (A B : State Ω k) := k - meet A B

theorem gap_comm (A B : State Ω k) : gap A B = gap B A := by
  rw [gap,gap,meet_comm]

theorem gap_count (A B : State Ω k) : (A.val \ B.val).card = gap A B := by
  have := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at this
  unfold gap meet
  omega

def Between (A B C : State Ω k) :=
  A.val ∩ B.val ⊆ C.val ∧ C.val ⊆ A.val ∪ B.val

theorem between_iff (A B C : State Ω k) : Between A B C ↔
    gap A B = gap A C + gap B C := by
  have e := card_union_add_card_inter (A.val ∩ C.val) (B.val ∩ C.val)
  rw [← union_inter_distrib_right,
    show (A.val ∩ C.val) ∩ (B.val ∩ C.val) = (A.val ∩ B.val) ∩ C.val by
      ext; simp] at e
  have e₁ := meet_le A B
  have e₂ := meet_le A C
  have e₃ := meet_le B C
  have h := C.property
  unfold gap meet at *
  constructor
  · rintro ⟨l,r⟩
    rw [inter_eq_left.mpr l,inter_eq_right.mpr r] at e
    omega
  intro g
  have u := card_le_card (inter_subset_left (s₁ := A.val ∩ B.val) (s₂ := C.val))
  have v := card_le_card (inter_subset_right (s₁ := A.val ∪ B.val) (s₂ := C.val))
  exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)),
    inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))⟩

theorem divide (e : gap A B = a+b) :
    ∃ C, Between A B C ∧ gap A C = a ∧ gap B C = b := by
  have u := meet_le A B
  unfold gap at e
  obtain ⟨C,h,g⟩ := Dyad.middle (Nat.sub_le k a) (Nat.sub_le k b)
    (show k-a+(k-b) = meet A B+k by omega) A B rfl
  rw [meet_comm C B] at g
  refine ⟨C,(between_iff _ _ _).mpr ?_,?_,?_⟩ <;> unfold gap <;> omega

end FracDenom.Exchange
