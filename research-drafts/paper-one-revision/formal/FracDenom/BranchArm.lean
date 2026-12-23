/-
Every term is read by one branch, with all integer values allowed.
Neither disjointness of the terms nor distinctness is required.
-/
import FracDenom.BranchSum

open Finset
namespace FracDenom.Branch.Contacts

variable {B Ω : Type} [DecidableEq Ω] {n s : ℕ} {C : Contacts B n}
    {A : B → Finset Ω} {T : Fin n → Finset Ω}

structure Reads (C : Contacts B n) (A : B → Finset Ω) (s : ℕ) (T : Fin n → Finset Ω) : Prop where
  sectors : Sectors s (A C.p) (A C.q) (A C.r)
  sub : ∀ i, T i ⊆ A C.p
  allow : ∀ i o, (o ∉ A C.q ∧ ∀ b ∈ C.row i, o ∉ A b) ↔ o ∈ A C.r ∨ o ∈ T i

namespace Reads

variable (h : C.Reads A s T)
include h

theorem raw (i : Fin n) (U : Finset Ω) (hp : Disjoint U (A C.p)) :
    (∃ L : Finset Ω, L.card = s ∧ Disjoint U L ∧ Disjoint L (A C.q) ∧
      ∀ b ∈ C.row i, Disjoint L (A b)) ↔ (U ∩ A C.r).card ≤ (T i).card := by
  have hd := (h.sectors.pr.symm.mono_right (h.sub i)).mono_left
    (sdiff_subset (t := U))
  have hc : s ≤ ((A C.r \ U) ∪ T i).card ↔ (U ∩ A C.r).card ≤ (T i).card := by
    have hs := card_sdiff_add_card_inter (A C.r) U
    rw [h.sectors.rc,inter_comm] at hs
    rw [card_union_of_disjoint hd]
    omega
  have he (o : Ω) : o ∈ (A C.r \ U) ∪ T i ↔
      o ∉ U ∧ o ∉ A C.q ∧ ∀ b ∈ C.row i, o ∉ A b := by
    rw [h.allow,mem_union,mem_sdiff]
    have : o ∈ T i → o ∉ U := fun a b => disjoint_left.mp hp b (h.sub i a)
    tauto
  rw [← hc]
  constructor
  · rintro ⟨L,hl,hu,hq,hb⟩
    rw [← hl]
    exact card_le_card fun o ho => (he o).mpr ⟨disjoint_left.mp hu.symm ho,
      disjoint_left.mp hq ho,fun a ha => disjoint_left.mp (hb a ha) ho⟩
  · intro hL
    obtain ⟨L,hs,hl⟩ := exists_subset_card_eq hL
    exact ⟨L,hl,disjoint_left.mpr (fun _ ho he' => ((he _).mp (hs he')).1 ho),
      disjoint_left.mpr (fun _ ho => ((he _).mp (hs ho)).2.1),
      fun b hb => disjoint_left.mpr (fun _ ho => ((he _).mp (hs ho)).2.2 b hb)⟩

theorem arm (i : Fin n) (H : Finset Ω) (hh : H.card = s) :
    C.Arm A s i H ↔ (H ∩ A C.q).card ≤ (T i).card := by
  have ht := h.sectors.swap.add (a := 0) (b := (T i).card) hh
  simp only [zero_add,zero] at ht
  rw [← ht]
  constructor
  · rintro ⟨U,L,hu,hl,hd,hp,hm,hq,hb⟩
    exact ⟨U,hu,hd,hp,(h.raw i U hp).mp ⟨L,hl,hm,hq,hb⟩⟩
  · rintro ⟨U,hu,hd,hp,he⟩
    obtain ⟨L,hl,hm,hq,hb⟩ := (h.raw i U hp).mpr he
    exact ⟨U,L,hu,hl,hd,hp,hm,hq,hb⟩

end Reads
end FracDenom.Branch.Contacts
