/-
Two extra lists distinguish the two regions of the palette.
The vertex E forces agreement off H, while F forces agreement on H.
-/
import FracDenom.RouteSplit

open Finset
namespace FracDenom.Exchange
open Excess Halves Balance Petal

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {A B C H : State Ω k}

def route : Rule := node idle
  (side₁₃ (.high 1) (side₂₃ (.high 1) (fan .edge .edge .edge)))
  (side₁₃ (.low 1) (side₂₃ (.low 1) (fan .edge .edge (.low 2))))

theorem route_rule : Sketch route 13 :=
  blank.node
    (((scheme_fan (by decide) (by decide) (by decide)).second (by decide)).first (by decide))
    (((scheme_fan (by decide) (by decide) (by decide)).second (by decide)).first (by decide))

theorem route_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : route.holds false m A B C) : gap A B = gap A C + gap B C := by
  obtain ⟨H,_,⟨ah,ch,E,ea,ec,eh⟩,bh,dh,F,fb,fc,fh⟩ := p
  change meet A H ≤ 1*m at ah
  change meet C H ≤ 1*m at ch
  change 1*m ≤ meet B H at bh
  change 1*m ≤ meet C H at dh
  have g := Petal.inside hn hk ea eh ec (by omega)
  have h := Petal.inside hn hk ec eh ea (by omega)
  have f := Petal.room hk fh fb fc
  rw [meet_comm B H] at bh
  rw [meet_comm C H] at dh ch
  unfold meet at dh bh ch
  have hb : H.val ∩ B.val = H.val ∩ (B.val ∪ C.val) :=
    eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) subset_union_left) (by omega)
  have hc : H.val ∩ C.val = H.val ∩ (B.val ∪ C.val) :=
    eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) subset_union_right) (by omega)
  apply (between_iff _ _ _).mp
  refine Split.between (H := H) (m := m) ⟨?_,hb.trans hc.symm,show (H.val ∩ C.val).card = m by omega⟩
  ext i
  have a : i ∈ C.val → i ∈ A.val ∪ H.val := fun e => g e
  have b : i ∈ A.val → i ∈ C.val ∪ H.val := fun e => h e
  simp only [mem_sdiff,mem_union] at a b ⊢
  tauto

theorem Split.fillF (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : Split m A B C H) (hb : gap B C ≤ 2*m) :
    ∃ F, apart F B ∧ apart F C ∧ meet F H = 2*m := by
  have u := remove H.val _ _ (subset_univ (B.val ∪ C.val))
  rw [inter_univ,H.property,inter_union_distrib_left,h.inside,union_idempotent,
    ← meet,h.count] at u
  have l := card_sdiff_add_card_eq_card (subset_univ (B.val ∪ C.val))
  rw [card_univ] at l
  have g := card_union_add_card_inter B.val C.val
  rw [B.property,C.property,← meet] at g
  unfold gap at hb
  obtain ⟨P,hp,ep,ip⟩ := take_in (a := 2*m) (b := k)
    (S := univ \ (B.val ∪ C.val)) (A := H.val) (by omega) (by omega) (by omega)
  have d := disjoint_union_left.mp (diff_left hp)
  exact ⟨⟨P,ep⟩,d.1.symm,d.2.symm,(meet_comm _ _).trans ip⟩

theorem route_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (e : Between A B C) (ha : gap A C ≤ m) (hb : gap B C ≤ 2*m) :
    route.holds true m A B C := by
  obtain ⟨H,h⟩ := split hn hk e ha hb
  obtain ⟨E,eh,ec,_⟩ := opposite hn hk H C h.count
  have l : A.val ⊆ H.val ∪ C.val := by
    intro i t
    have f := Finset.ext_iff.mp h.outside i
    simp only [mem_sdiff,mem_union] at f ⊢
    tauto
  have ea : apart E A := (disjoint_union_right.mpr ⟨eh,ec⟩).mono_right l
  obtain ⟨F,fb,fc,fh⟩ := h.fillF hn hk hb
  have ah := (meet_comm A H).trans h.counts.1
  have bh := (meet_comm B H).trans h.counts.2
  have ch := (meet_comm C H).trans h.count
  exact ⟨H,trivial,⟨show meet A H = 1*m by omega,show meet C H = 1*m by omega,
    E,ea,ec,eh⟩,show 1*m = meet B H by omega,show 1*m = meet C H by omega,
    F,fb,fc,fh.symm⟩

end FracDenom.Exchange
