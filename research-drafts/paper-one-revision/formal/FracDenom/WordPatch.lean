/-
Divide the original named symbols into a satisfying subword and a bounded
number of arbitrary pieces. Every name at the anchor is retained.
-/
import FracDenom.TrialPack
import FracDenom.WordCut

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V W C E : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : W → V} {s t d m n k L : ℕ} {σ : Fin s → W → Bool}

lemma WordOccurs.empty (σ : Fin 0 → W → Bool) (n : ℕ) : WordOccurs G a b σ n :=
  ⟨Fin n,inferInstance,inferInstance,⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩,
    Fintype.card_fin _,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

lemma WordOccurs.paste (e : Fin d ⊕ Fin t ≃ Fin s)
    (hl : WordOccurs G a b (fun i => σ (e (.inl i))) m)
    (hr : WordOccurs G a b (fun i => σ (e (.inr i))) n) : WordOccurs G a b σ (m+n) := by
  have he : d+t = s := by simpa using Fintype.card_congr e
  subst s
  exact WordOccurs.glue (w := σ) e hl hr

namespace Direct
open Sectors
variable {Y : Sys W C E} {x z : W → ℕ}

lemma Horizon.any_word (h : Horizon Y L G a b) (hk : s ≤ k * L)
    (σ : Fin s → W → Bool) : WordOccurs G a b σ (3*s+k) := by
  induction k generalizing s with
  | zero =>
    have : s = 0 := by omega
    subst s; exact WordOccurs.empty _ _
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    let t := min s L
    let d := s-t
    have he : d+t = s := by unfold d t; omega
    let e : Fin d ⊕ Fin t ≃ Fin s := finSumFinEquiv.trans (finCongr he)
    have hl := ih (s := d) (by unfold d t; omega) (fun i => σ (e (.inl i)))
    have hright (τ : Fin t → W → Bool) : WordOccurs G a b τ (3*t+1) := by
      by_cases hp : 1 ≤ t
      · exact h.openWord _ hp (min_le_right _ _) τ
      · have he : t = 0 := by omega
        revert τ; rw [he]; exact fun _ => WordOccurs.empty _ _
    rw [show 3*s+k.succ = 3*d+k+(3*t+1) by omega]
    exact WordOccurs.paste e hl (hright _)

lemma Horizon.of_batch (h : Horizon Y L G a b) (hb : Batch Y σ) :
    WordOccurs G a b σ (3*s) := by
  cases s with
  | zero => exact WordOccurs.empty _ _
  | succ s => exact (h.word _ (by omega) _).mpr hb

theorem Horizon.augment (h : Horizon Y L G a b) (hx : Attains Y t x)
    (hs : t ≤ s) (hk : s-t ≤ k * L) (hz : ∀ i, x i ≤ z i ∧ z i ≤ x i + (s-t)) :
    Occurs G a b s (3*s+k) z := by
  obtain ⟨τ,hτ,hx⟩ := hx
  have ht : Occurs G a b t (3*t) x := (funext hx : freq τ = x) ▸ (h.of_batch hτ).occurs
  obtain ⟨ρ,hρ⟩ := word_of_counts (s := s-t) (z-x)
    (fun i => by have := hz i; simp only [Pi.sub_apply]; omega)
  have hr : Occurs G a b (s-t) (3*(s-t)+k) (z-x) := hρ ▸ (h.any_word hk ρ).occurs
  have hu := ht.add hr
  rwa [show 3*t+(3*(s-t)+k)=3*s+k by omega,Nat.add_sub_of_le hs,
    show x+(z-x)=z from funext fun i => Nat.add_sub_of_le (hz i).1] at hu

variable [Fintype W] [DecidableEq W]

/-- The subword indexed by S is returned in the first block of the equivalence. -/
lemma split_indices (σ : Fin s → W → Bool) (S : Finset (Fin s)) :
    ∃ e : Fin S.card ⊕ Fin (s-S.card) ≃ Fin s,
      hist (fun i => σ (e (.inl i))) univ = hist σ S := by
  let p (i) := i ∈ S
  let l : Fin S.card ≃ {i // p i} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have ht : Fintype.card {i // ¬p i} = s-S.card := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  let r := (Fintype.equivFinOfCardEq ht).symm
  refine ⟨(Equiv.sumCongr l r).trans (Equiv.sumCompl p),funext fun a => ?_⟩
  unfold hist
  rw [card_filter,card_filter,Finset.sum_subtype S (fun _ => Iff.rfl)
    (fun j => if σ j = a then 1 else (0:ℕ))]
  exact Equiv.sum_comp l (fun j => if σ j.1 = a then 1 else (0:ℕ))

variable [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

theorem Keeps.repair (hs : Keeps Y σ d) (h : Horizon Y L G a b) (hd : d ≤ k*L) :
    WordOccurs G a b σ (3*s+k) := by
  obtain ⟨S,hv,hl⟩ := hs
  obtain ⟨e,he⟩ := split_indices σ S
  have hb : Batch Y (fun i => σ (e (.inl i))) := Valid.batch (he.symm ▸ hv)
  have hc : S.card ≤ s := by simpa using card_le_univ S
  rw [show 3*s+k = 3*S.card+(3*(s-S.card)+k) by omega]
  exact WordOccurs.paste e (h.of_batch hb) (h.any_word (hl.trans hd) _)

open Classical in
theorem Horizon.word_price (h : Horizon Y L G a b) (hs : 1 ≤ s)
    (hw : WordOccurs G a b σ (3*s+1)) :
    Reading.word.cost G a b σ = if Batch Y σ then 3*s else 3*s+1 := by
  have hc : WordOccurs G a b σ (Reading.word.cost G a b σ) :=
    Reading.word.realizes h.ports.free σ
  have hl := hc.occurs.lower h.ports.left
  split
  · exact le_antisymm (Reading.word.cost_le ((h.word _ hs _).mpr ‹_›)) hl
  · refine le_antisymm (Reading.word.cost_le hw) ?_
    have hne : Reading.word.cost G a b σ ≠ 3*s :=
      fun e => ‹¬ Batch Y σ› ((h.word _ hs _).mp (e ▸ hc))
    omega

end Direct
end FracDenom
