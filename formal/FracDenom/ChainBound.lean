/-
A descent bound with a finite set of labels. Below any given state,
strictly comparable states have different labels. A step decreases
the weight by at most B. There are thus at most q-1 steps.
-/
import FracDenom.Parts

open Finset SimpleGraph
namespace FracDenom

lemma labelled_descent {A : Type} {B q : ℕ} (w c : A → ℕ) (P : A → Prop) (R : A → A → Prop)
    (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (hc : ∀ x, c x < q) (hh : ∀ x y, P x → R x y → w y ≤ w x)
    (hu : ∀ x y, P x → P y → R x y → w y < w x → c y ≠ c x)
    (hd : ∀ x, P x → 0 < w x → ∃ y, P y ∧ R x y ∧ w y < w x ∧ w x ≤ w y + B)
    (a : A) (ha : P a) : w a ≤ (q-1)*B := by
  have aux (S : Finset ℕ) (x : A) (hx : P x) (hs : ∀ y, P y → R x y → c y ∈ S) :
      w x + B ≤ S.card * B := by
    induction S using Finset.strongInductionOn generalizing x with
    | _ S ih =>
      have hm := hs x hx (hr _)
      have hn : 0 < S.card := card_pos.mpr ⟨_,hm⟩
      by_cases hpos : 0 < w x
      · obtain ⟨y,hy,he,hl,hb⟩ := hd x hx hpos
        have lo := ih _ (erase_ssubset hm) y hy (fun z pz hz =>
          mem_erase.mpr ⟨hu x z hx pz (ht x y z he hz) ((hh y z hy hz).trans_lt hl),
            hs z pz (ht x y z he hz)⟩)
        rw [card_erase_of_mem hm] at lo
        exact le_trans (Nat.add_le_add_right (hb.trans lo) _) (by
          rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hn])
      · simpa [Nat.eq_zero_of_not_pos hpos] using Nat.le_mul_of_pos_left B hn
  have h := aux (range q) a ha (fun y _ _ => mem_range.mpr (hc y))
  have hq : 0 < q := Nat.zero_lt_of_lt (hc a)
  rw [card_range,← Nat.sub_add_cancel hq, Nat.succ_mul] at h
  exact Nat.le_of_add_le_add_right h

namespace Fold
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {G : SimpleGraph V} {s q t : ℕ} {f : Fold G Ω s} {S : Finset Ω}

private lemma Part.no_multiple (h : f.Part S t) (a : V) (hq : 0 < q)
    (hn : ∀ U ⊆ S, ∀ d, f.Part U d → q ∣ d → U = ∅) :
    S.card ≤ (q-1) * atomBound (Fintype.card V) := by
  let P := fun U : Finset Ω => U ⊆ S ∧ ∃ u, f.Part U u
  let c := fun U : Finset Ω => (U ∩ f.colors a).card % q
  refine labelled_descent Finset.card c P (· ⊇ ·) (fun _ => Subset.rfl)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) (fun _ => Nat.mod_lt _ hq)
    (fun _ _ _ h₁ => card_le_card h₁) ?_ ?_ S ⟨Subset.rfl,_,h⟩
  · rintro X Y ⟨hx,u,hu⟩ ⟨-,v,hw⟩ he hl eq
    unfold c at eq
    rw [hu a,hw a] at eq
    have hd := (Nat.modEq_iff_dvd' (hu.mono hw he a)).mp eq
    have hz := hn _ (sdiff_subset.trans hx) _ (hu.sdiff hw he) hd
    have hl' := card_sdiff_of_subset he
    rw [hz,card_empty] at hl'
    omega
  · rintro X ⟨hx,u,hu⟩ hp
    obtain ⟨T,he,hl,hb,v,hw⟩ := hu.small a hp
    refine ⟨X \ T,⟨sdiff_subset.trans hx,_,hu.sdiff hw he⟩,sdiff_subset,?_⟩
    have hle := card_le_card he
    rw [card_sdiff_of_subset he]
    omega

lemma Part.residue (h : f.Part S t) (a : V) (hq : 0 < q) :
    ∃ U ⊆ S, ∃ u, f.Part U u ∧ q ∣ t-u ∧
      U.card ≤ (q-1)*atomBound (Fintype.card V) := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases hn : ∀ U ⊆ S, ∀ d, f.Part U d → q ∣ d → U = ∅
    · exact ⟨S,Subset.rfl,t,h,by simp,h.no_multiple a hq hn⟩
    push Not at hn
    obtain ⟨U,hu,d,hd,he,hne⟩ := hn
    have hp : S \ U ⊂ S := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨o,ho⟩ := hne
      exact ⟨o,hu ho,fun h => (mem_sdiff.mp h).2 ho⟩)
    have h' := h.sdiff hd hu
    obtain ⟨T,ht,u,hh,hv,hb⟩ := ih _ hp h'
    refine ⟨T,ht.trans sdiff_subset,u,hh,?_,hb⟩
    have := h'.mono hh ht a
    have := h.mono hd hu a
    rw [show t-u = d+(t-d-u) by omega]
    exact dvd_add he hv

theorem residue (f : Fold G Ω s) (a : V) (hq : 0 < q) :
    ∃ U : Finset Ω, ∃ u, f.Part U u ∧ q ∣ s-u ∧
      U.card ≤ (q-1)*atomBound (Fintype.card V) := by
  obtain ⟨U,-,u,h⟩ := f.whole.residue a hq
  exact ⟨U,u,h⟩

end Fold
end FracDenom
