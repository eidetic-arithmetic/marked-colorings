/-
Exact extension of lists across the shift and series operations.
The overlap on the input side is prescribed, with no extra symbols.
-/
import FracDenom.HalfFill

open Finset
namespace FracDenom.Dyad
open Halves Excess

variable {Ω : Type} [DecidableEq Ω] {k x y z a e : ℕ}

theorem triangle (A B C : State Ω k) :
    meet A B + meet B C ≤ meet A C + k := by
  have h := card_union_add_card_inter (B.val ∩ A.val) (B.val ∩ C.val)
  have h₁ := card_le_card (union_subset
    (inter_subset_left (s₁ := B.val) (s₂ := A.val))
    (inter_subset_left (s₁ := B.val) (s₂ := C.val)))
  have h₂ := card_le_card (inter_subset_inter
    (inter_subset_right (s₁ := B.val) (s₂ := A.val))
    (inter_subset_right (s₁ := B.val) (s₂ := C.val)))
  rw [B.property] at h₁
  rw [meet_comm A B]
  unfold meet
  omega

theorem middle (hx : x ≤ k) (hy : y ≤ k) (he : x+y = z+k)
    (A C : State Ω k) (hz : meet A C = z) :
    ∃ B : State Ω k, meet A B = x ∧ meet B C = y := by
  have h₀ := A.property
  have h₁ := C.property
  unfold meet at hz
  obtain ⟨R,hR,hr,hx'⟩ := exists_subsuperset_card_eq
    (inter_subset_left (s₁ := A.val) (s₂ := C.val)) (show (A.val ∩ C.val).card ≤ x by omega)
    (by omega)
  obtain ⟨S,hS,hs,hy'⟩ := exists_subsuperset_card_eq
    (inter_subset_right (s₁ := A.val) (s₂ := C.val)) (show (A.val ∩ C.val).card ≤ y by omega)
    (by omega)
  have h₂ := card_union_add_card_inter R S
  rw [show R ∩ S = A.val ∩ C.val from Subset.antisymm
    (inter_subset_inter hr hs) (subset_inter hR hS)] at h₂
  let B : State Ω k := ⟨R ∪ S,by omega⟩
  have h₃ : x ≤ meet A B := hx'.ge.trans (card_le_card (subset_inter hr subset_union_left))
  have h₄ : y ≤ meet B C := hy'.ge.trans (card_le_card (subset_inter subset_union_right hs))
  have h₅ := triangle A B C
  unfold meet at *
  exact ⟨B,by omega⟩

structure Shift (A B C P Q : State Ω k) : Prop where
  ac : apart A P
  ad : apart A Q
  cc : apart C P
  cd : apart C Q
  cb : apart C B

variable [Fintype Ω] {A B C P Q : State Ω k}

theorem Shift.bound (h : Shift A B C P Q) (hn : Fintype.card Ω = 8*a+3*e)
    (hk : k = 3*a+e) : meet A B+a ≤ meet P Q := by
  have h₁ := room A B (X := C.val) h.cb
  have h₂ := card_le_univ ((A.val ∪ C.val) ∪ (P.val ∪ Q.val))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨h.ac,h.ad⟩,disjoint_union_right.mpr ⟨h.cc,h.cd⟩⟩)] at h₂
  have h₃ := card_union_add_card_inter A.val C.val
  have h₄ := card_union_add_card_inter P.val Q.val
  rw [A.property,C.property] at h₃
  rw [P.property,Q.property] at h₄
  unfold meet at *
  omega

theorem expand (hn : Fintype.card Ω = 8*a+3*e) (hk : k = 3*a+e)
    (P Q : State Ω k) (hp : x+a ≤ meet P Q) :
    ∃ A B C : State Ω k, meet A B = x ∧ Shift A B C P Q := by
  have hu := card_sdiff_add_card_eq_card (subset_univ (P.val ∪ Q.val))
  rw [card_univ] at hu
  have ht := card_union_add_card_inter P.val Q.val
  rw [P.property,Q.property] at ht
  have hx := meet_le P Q
  unfold meet at hp hx
  obtain ⟨U,hU,W,hW,hu',hw',hm⟩ := portion (univ \ (P.val ∪ Q.val))
    (show Allowed _ k k (k-x) by unfold Allowed; omega)
  let A : State Ω k := ⟨U,hu'⟩
  let C : State Ω k := ⟨W,hw'⟩
  have h₁ := card_sdiff_add_card_inter U W
  obtain ⟨B,hB,hb⟩ := on_exterior A (U := C.val) (b := x)
    (by rw [C.property]; omega) (by change x ≤ (U \ W).card; omega)
  have h₂ := room A B hB
  change (U ∩ W).card + meet A B ≤ k at h₂
  have h₃ (T) (ht : T ⊆ univ \ (P.val ∪ Q.val)) : Disjoint T P.val ∧ Disjoint T Q.val :=
    disjoint_union_right.mp (disjoint_left.mpr fun _ h g => (mem_sdiff.mp (ht h)).2 g)
  exact ⟨A,B,C,by omega,(h₃ _ hU).1,(h₃ _ hU).2,(h₃ _ hW).1,(h₃ _ hW).2,hB⟩

theorem halve (hn : Fintype.card Ω = 8*a+3*e) (hk : k = 3*a+e)
    (hx : a ≤ x) (hy : a ≤ y) (hh : y+2*e ≤ 2*a) (he : x+a = 2*y+5*e)
    (P Q : State Ω k) (hp : meet P Q = y) :
    ∃ A B : State Ω k, meet A B = x ∧ step (2*a+e) A B P Q := by
  have h := backward_wide (by omega : Fintype.card Ω = 2*k+(2*a+e)) hk rfl
    (u := x-a) (v := y-a) (.inr (by omega)) (by omega) (by omega) P Q (by omega)
  rwa [show a+(x-a) = x by omega] at h

end FracDenom.Dyad
