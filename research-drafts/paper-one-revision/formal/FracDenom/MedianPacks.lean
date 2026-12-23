/-
Place disjoint lists, with room to prescribe two of them.
-/
import FracDenom.MedianLabel

open Finset SimpleGraph
namespace FracDenom.Median

variable {α I : Type} [DecidableEq α] {s c : ℕ} {i j : I}
    {S : Finset I} {E A H K : Finset α} {C : I → Finset α}

structure Pack (S : Finset I) (E : Finset α) (s : ℕ) (C : I → Finset α) : Prop where
  size : ∀ i ∈ S, (C i).card = s
  within : ∀ i ∈ S, C i ⊆ E
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i) (C j)

variable [DecidableEq I]

theorem Pack.add (h : Pack S (E \ H) s C) (hi : i ∉ S) (he : H ⊆ E) (hh : H.card = s) :
    Pack (insert i S) E s (Function.update C i H) := by
  have ha j hj : C j ⊆ E := (h.within j hj).trans sdiff_subset
  have hb j hj : Disjoint (C j) H := sdiff_disjoint.mono_left (h.within j hj)
  have hn j (hj : j ∈ S) : j ≠ i := fun e => hi (e ▸ hj)
  constructor
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · rwa [Function.update_self]
    rw [Function.update_of_ne (hn k hk)]
    exact h.size _ hk
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · rwa [Function.update_self]
    rw [Function.update_of_ne (hn k hk)]
    exact ha _ hk
  intro k hk l hl e
  rcases mem_insert.mp hk with rfl|uk <;> rcases mem_insert.mp hl with rfl|ul
  · contradiction
  · rw [Function.update_self,Function.update_of_ne e.symm]
    exact (hb l ul).symm
  · rw [Function.update_self,Function.update_of_ne e]
    exact hb k uk
  rw [Function.update_of_ne (hn k uk),Function.update_of_ne (hn l ul)]
  exact h.apart k uk l ul e

theorem pack (h : S.card*s ≤ E.card) : ∃ C, Pack S E s C := by
  induction S using Finset.induction_on generalizing E with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul] at h
    obtain ⟨H,he,hh⟩ := exists_subset_card_eq (show s ≤ E.card by omega)
    obtain ⟨C,hc⟩ := ih (E := E \ H) (by rw [card_sdiff_of_subset he,hh]; omega)
    exact ⟨_,hc.add hi he hh⟩

theorem two_packs (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j)
    (h : S.card*s ≤ E.card) (he : H ⊆ E) (hf : K ⊆ E) (hg : Disjoint H K)
    (hh : H.card = s) (hk : K.card = s) : ∃ C, Pack S E s C ∧ C i = H ∧ C j = K := by
  have hl : K ⊆ E \ H := fun _ e => mem_sdiff.mpr ⟨hf e,disjoint_right.mp hg e⟩
  have hu : j ∈ S.erase i := mem_erase.mpr ⟨hn.symm,hj⟩
  have hb : ((S.erase i).erase j).card*s ≤ ((E \ H) \ K).card := by
    rw [card_erase_of_mem hu,card_erase_of_mem hi,card_sdiff_of_subset hl,card_sdiff_of_subset he,
      hh,hk,Nat.sub_mul,Nat.sub_mul,one_mul]
    omega
  obtain ⟨C,hc⟩ := pack hb
  have h1 := hc.add (notMem_erase j _) hl hk
  rw [insert_erase hu] at h1
  have h2 := h1.add (notMem_erase i _) he hh
  rw [insert_erase hi] at h2
  exact ⟨_,h2,Function.update_self ..,by rw [Function.update_of_ne hn.symm,Function.update_self]⟩

end FracDenom.Median
