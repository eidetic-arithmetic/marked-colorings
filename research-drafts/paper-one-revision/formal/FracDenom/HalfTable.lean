/-
The integer table for one block. Even with a prescribed output
pair the input may have any intersection in the asserted range.
-/
import FracDenom.HalfPortion

open Finset
namespace FracDenom.Halves
open Excess

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {a b e k u v z : ℕ}

theorem top (hu : u ≤ a ∨ z+b ≤ a) (hb : b ≤ e) (hz : z = v+b) (ha : z ≤ a)
    (hx : u ≤ 2*v+5*b) :
    a+u ≤ min z (a-b) + min (a-z+e-b) b + min (a-z) e + min (a+b+z) (2*a) := by
  have h₁ : min (a-z) b ≤ min (a-z+e-b) b := by omega
  have h₂ : min (a-z) b ≤ min (a-z) e := by omega
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left h₁ (min z (a-b))) h₂) (min (a+b+z) (2*a)))
  clear h₁ h₂
  omega

theorem table_numbers (hu : u ≤ a ∨ v+2*e ≤ a) (hv : v ≤ a) (hx : u ≤ 2*v+5*e)
    (hb : b = min e (a-v)) (hz : z = v+b) :
    ∃ i j l m,
      Allowed (a+v) z (a-b) i ∧
      Allowed (2*a+e-v) (a-z+e-b) b j ∧
      Allowed (2*a+e-v) (a-z) e l ∧
      Allowed (3*a+e+v) (a+b+z) (2*a) m ∧
      a+u = i+j+l+m := by
  have htop := top (a := a) (u := u) (by omega) (show b ≤ e by omega) hz (by omega) (by omega)
  exact four (by omega) (by omega) (by omega) (by omega) (by omega) htop

set_option maxHeartbeats 600000 in
theorem table (hn : Fintype.card Ω = 8*a+3*e) (hk : k = 3*a+e)
    (hu : u ≤ a ∨ v+2*e ≤ a) (hv : v ≤ a) (hx : u ≤ 2*v+5*e)
    (C D : State Ω k) (hy : meet C D = a+v) :
    ∃ A B : State Ω k, meet A B = a+u ∧
      a ≤ meet A C ∧ a ≤ meet A D ∧ a ≤ meet B C ∧ a ≤ meet B D ∧
      2*a ≤ (C.val \ A.val).card ∧ 2*a ≤ (D.val \ A.val).card ∧
      a ≤ ((C.val \ A.val) ∩ (D.val \ A.val)).card + e ∧
      2*a ≤ (B.val \ (C.val ∪ D.val)).card := by
  let b := min e (a-v)
  let z := v+b
  obtain ⟨i,j,l,m,h₁,h₂,h₃,h₄,hw⟩ := table_numbers hu hv hx (b := b) (z := z) rfl rfl
  have hc := C.property
  have hd := D.property
  unfold meet at hy
  have eq₁ := card_sdiff_add_card_inter C.val D.val
  have eq₂ := card_sdiff_add_card_inter D.val C.val
  rw [inter_comm] at eq₂
  have eq₃ := card_union_add_card_inter C.val D.val
  have eq₄ := card_sdiff_add_card_eq_card (subset_univ (C.val ∪ D.val))
  rw [card_univ] at eq₄
  rw [← hy] at h₁
  rw [show 2*a+e-v = (C.val \ D.val).card by clear * - hc hk hy eq₁; omega] at h₂
  rw [show 2*a+e-v = (D.val \ C.val).card by clear * - hd hk hy eq₂; omega] at h₃
  rw [show 3*a+e+v = (univ \ (C.val ∪ D.val)).card by clear * - hn hk hc hd eq₃ eq₄ hy; omega] at h₄
  obtain ⟨P,hP,T,hT,hp,ht,hi⟩ := portion _ h₁
  obtain ⟨Q,hQ,U,hU,hq,hu',hj⟩ := portion _ h₂
  obtain ⟨R,hR,V,hV,hr,hv',hl⟩ := portion _ h₃
  obtain ⟨S,hS,W,hW,hs,hw',hm⟩ := portion _ h₄
  have ha : Parts C.val D.val P Q R S :=
    ⟨hP,hQ,hR,fun _ h => (mem_sdiff.mp (hS h)).2⟩
  have hb : Parts C.val D.val T U V W :=
    ⟨hT,hU,hV,fun _ h => (mem_sdiff.mp (hW h)).2⟩
  obtain ⟨hA,hAC,hAD,hAI⟩ := ha.tally
  obtain ⟨hB,hBC,hBD,hBI⟩ := hb.tally
  have hb' : b ≤ e ∧ z ≤ a ∧ z = v+b := by unfold z b; clear * - hv; omega
  have hAk : (pack P Q R S).card = k := by clear * - hA hp hq hr hs hk hb'; omega
  have hBk : (pack T U V W).card = k := by clear * - hB ht hu' hv' hw' hk hb'; omega
  refine ⟨⟨pack P Q R S,hAk⟩,⟨pack T U V W,hBk⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (ha.common hb).trans (by rw [hi,hj,hl,hm,hw])
  · exact (show a ≤ (pack P Q R S ∩ C.val).card by clear * - hp hq hb' hAC; omega)
  · exact (show a ≤ (pack P Q R S ∩ D.val).card by clear * - hp hr hb' hAD; omega)
  · exact (show a ≤ (pack T U V W ∩ C.val).card by clear * - ht hu' hb' hBC; omega)
  · exact (show a ≤ (pack T U V W ∩ D.val).card by clear * - ht hv' hb' hBD; omega)
  · have h := card_sdiff_add_card_inter C.val (pack P Q R S)
    rw [inter_comm] at h
    simp only; clear * - hc h hp hq hb' hAC hk; omega
  · have h := card_sdiff_add_card_inter D.val (pack P Q R S)
    rw [inter_comm] at h
    simp only; clear * - hd h hp hr hb' hAD hk; omega
  · have h := card_sdiff_add_card_inter (C.val ∩ D.val) (pack P Q R S)
    rw [inter_comm (C.val ∩ D.val) (pack P Q R S)] at h
    simp only
    rw [show (C.val \ pack P Q R S) ∩ (D.val \ pack P Q R S) =
      (C.val ∩ D.val) \ pack P Q R S by ext; simp; tauto]
    clear * - h hp hAI hy hb'; omega
  · have h := card_sdiff_add_card_inter (pack T U V W) (C.val ∪ D.val)
    have h' := card_union_add_card_inter (pack T U V W ∩ C.val) (pack T U V W ∩ D.val)
    rw [← inter_union_distrib_left,show (pack T U V W ∩ C.val) ∩ (pack T U V W ∩ D.val) =
      pack T U V W ∩ (C.val ∩ D.val) by ext; simp; tauto] at h'
    simp only; clear * - h h' hb' hBC hBD hBI ht hu' hv' hBk hk; omega

end FracDenom.Halves
