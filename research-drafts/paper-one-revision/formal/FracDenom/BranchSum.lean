/-
Local addition on actual symbol sets. All three sectors have size s.
A parent can be avoided exactly up to the sum of the two capacities.
-/
import FracDenom.BranchTrack

open Finset
namespace FracDenom.Branch

variable {Ω : Type} [DecidableEq Ω] {P Q R H U : Finset Ω} {s a b : ℕ}

structure Sectors (s : ℕ) (P Q R : Finset Ω) : Prop where
  pc : P.card = s
  qc : Q.card = s
  rc : R.card = s
  pq : Disjoint P Q
  pr : Disjoint P R
  qr : Disjoint Q R
  all : ∀ o, o ∈ P ∨ o ∈ Q ∨ o ∈ R

theorem partition [Fintype Ω] (hn : Fintype.card Ω = 3*s)
    (hp : P.card = s) (hq : Q.card = s) (hr : R.card = s)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R) :
    Sectors s P Q R := by
  refine ⟨hp,hq,hr,pq,pr,qr,?_⟩
  have h : P ∪ (Q ∪ R) = univ := by
    rw [← card_eq_iff_eq_univ,card_union_of_disjoint (disjoint_union_right.mpr ⟨pq,pr⟩),
      card_union_of_disjoint qr,hp,hq,hr,hn]
    omega
  intro o
  simpa only [mem_union] using (show o ∈ P ∪ (Q ∪ R) by rw [h]; exact mem_univ _)

theorem zero : (H ∩ P).card ≤ 0 ↔ Disjoint H P := by
  rw [Nat.le_zero,card_eq_zero,disjoint_iff_inter_eq_empty]

namespace Sectors

variable (h : Sectors s P Q R)
include h

omit [DecidableEq Ω] in
theorem swap : Sectors s Q P R := ⟨h.qc,h.pc,h.rc,h.pq.symm,h.qr,h.pr,
  fun o => by have := h.all o; tauto⟩

omit [DecidableEq Ω] in
theorem flip : Sectors s R Q P := ⟨h.rc,h.qc,h.pc,h.qr.symm,h.pr.symm,h.pq.symm,
  fun o => by have := h.all o; tauto⟩

theorem counts (H : Finset Ω) :
    (H ∩ P).card + ((H ∩ Q).card + (H ∩ R).card) = H.card := by
  rw [← card_union_of_disjoint (h.qr.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left,← card_union_of_disjoint
      ((disjoint_union_right.mpr ⟨h.pq,h.pr⟩).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left]
  exact congrArg card (inter_eq_left.mpr fun x _ => by simpa using h.all x)

theorem room (hh : H.card = s) : (H ∩ P).card ≤ (Q \ H).card := by
  have c := h.counts H
  have e := card_sdiff_add_card_inter Q H
  rw [inter_comm Q H,h.qc] at e
  omega

theorem add (hh : H.card = s) :
    (∃ F : Finset Ω, F.card = s ∧ Disjoint F H ∧
      (F ∩ Q).card ≤ a ∧ (F ∩ R).card ≤ b) ↔ (H ∩ P).card ≤ a+b := by
  constructor
  · rintro ⟨F,hf,hd,ha,hb⟩
    have hu : (F ∩ P).card + (H ∩ P).card ≤ P.card := by
      rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have := h.counts F
    rw [h.pc] at hu
    omega
  · intro he
    let c := min (H ∩ P).card a
    let d := (H ∩ P).card - c
    have hc : c ≤ (H ∩ P).card := min_le_left ..
    have hb : d ≤ b := by unfold d c; omega
    obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (hc.trans (h.room hh))
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq
      ((Nat.sub_le _ c).trans (h.swap.flip.swap.room hh))
    have hxq := hX.trans sdiff_subset
    have hyr := hY.trans sdiff_subset
    have hyq := (h.qr.symm.mono_left hyr)
    have hxr := h.qr.mono_left hxq
    have h1 := (h.pq.mono_left (sdiff_subset (t := H)))
    have h2 := (h.pr.mono_left (sdiff_subset (t := H)))
    have hxy := hxr.mono_right hyr
    refine ⟨(P \ H) ∪ (X ∪ Y),?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨h1.mono_right hxq,h2.mono_right hyr⟩),
        card_union_of_disjoint hxy,hx,hy]
      have hm := card_sdiff_add_card_inter P H
      rw [inter_comm P H,h.pc] at hm
      omega
    · exact disjoint_union_left.mpr ⟨sdiff_disjoint,
        disjoint_union_left.mpr ⟨sdiff_disjoint.mono_left hX,sdiff_disjoint.mono_left hY⟩⟩
    · rw [union_inter_distrib_right,union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp h1,disjoint_iff_inter_eq_empty.mp hyq,
        inter_eq_left.mpr hxq,union_empty,empty_union,hx]
      exact min_le_right ..
    · rw [union_inter_distrib_right,union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp h2,disjoint_iff_inter_eq_empty.mp hxr,
        inter_eq_left.mpr hyr,empty_union,empty_union,hy]
      exact hb

theorem initial (hh : H.card = s) :
    (∃ F : Finset Ω, F.card = s ∧ Disjoint F Q ∧ Disjoint F R ∧ Disjoint F H) ↔
      (H ∩ P).card ≤ 0 := by
  rw [← Nat.zero_add (0:ℕ),← h.add hh]
  simp only [zero]
  exact ⟨fun ⟨F,hf,a,b,c⟩ => ⟨F,hf,c,a,b⟩,fun ⟨F,hf,c,a,b⟩ => ⟨F,hf,a,b,c⟩⟩

end Sectors
end FracDenom.Branch
