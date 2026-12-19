/-
Retain a tight part of any fold. At rational optimum p/q the loss is
bounded by the integer excess times the largest allowed atom size.
-/
import FracDenom.Parts

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Fold

variable {V Ω : Type} [Fintype V] [DecidableEq V] [DecidableEq Ω] {G : SimpleGraph V}
    {s t p q B : ℕ} {f : Fold G Ω s} {S : Finset Ω}

lemma Part.lower (h : f.Part S t) (hχ : fracChromaticNumber G = (p : ℝ) / q) (hq : 0 < q) :
    p*t ≤ q*S.card := by
  by_cases ht : 0 < t
  · have he := h.hasFold.ratio ht
    rw [hχ,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (S.card : ℝ)] at he
    exact_mod_cast he
  · rw [show t = 0 by omega,mul_zero]; omega

theorem Split.retain (h : f.Split B S t)
    (hχ : fracChromaticNumber G = (p : ℝ) / q) (hq : 0 < q) :
    ∃ T ⊆ S, ∃ u, f.Part T u ∧ q*T.card = p*u ∧
      S.card - T.card ≤ (q*S.card - p*t)*B := by
  induction h with
  | empty => exact ⟨∅,Subset.rfl,0,Part.empty,by simp,by simp⟩
  | @step U W d e hu hw hd _ hb ih =>
    obtain ⟨T,hT,u,ht,he,hl⟩ := ih
    have h₁ := hu.part.lower hχ hq
    have h₂ := hw.lower hχ hq
    have hc := card_le_card hT
    rcases h₂.eq_or_lt with h|h
    · have hdt : Disjoint T W := hd.mono_left hT
      refine ⟨T ∪ W,union_subset_union hT Subset.rfl,u+e,ht.union hw hdt,?_,?_⟩
      · rw [card_union_of_disjoint hdt,mul_add,he,← h,mul_add]
      · rw [card_union_of_disjoint hdt,card_union_of_disjoint hd,Nat.mul_add,Nat.mul_add]
        rw [show q*U.card+q*W.card-(p*d+p*e) = q*U.card-p*d by omega]
        omega
    · refine ⟨T,hT.trans subset_union_left,u,ht,he,?_⟩
      rw [card_union_of_disjoint hd,Nat.mul_add,Nat.mul_add]
      have hbig := Nat.mul_le_mul_right B
        (show q*U.card - p*d + 1 ≤ q*U.card+q*W.card-(p*d+p*e) by omega)
      rw [add_mul,one_mul] at hbig
      omega

variable [Fintype Ω]

/-- This statement retains the original palette names and memberships. -/
theorem retain (f : Fold G Ω s) (a : V)
    (hχ : fracChromaticNumber G = (p : ℝ) / q) (hq : 0 < q) :
    ∃ T : Finset Ω, ∃ u, f.Part T u ∧ q*T.card = p*u ∧
      s-u ≤ Fintype.card Ω - T.card ∧
      Fintype.card Ω - T.card ≤ (q*Fintype.card Ω-p*s)*atomBound (Fintype.card V) := by
  obtain ⟨T,hT,u,ht,he,hl⟩ := (f.split_palette a).retain hχ hq
  refine ⟨T,u,ht,he,?_,by simpa only [card_univ] using hl⟩
  simpa only [card_sdiff_of_subset hT,card_univ] using (f.whole.sdiff ht hT).le a

/-- An atom is a nonempty palette with no proper nonempty part. -/
def Atom (f : Fold G Ω s) : Prop :=
  0 < Fintype.card Ω ∧ ∀ S : Finset Ω, ∀ t, f.Part S t → 0 < S.card → S = univ

theorem Atom.bound (h : f.Atom) (a : V) : Fintype.card Ω ≤ atomBound (Fintype.card V) := by
  obtain ⟨T,-,hp,hb,t,ht⟩ := f.whole.small a (by simpa using h.1)
  simpa [h.2 T t ht hp] using hb

lemma Part.lower_three (h : f.Part S t) (hχ : fracChromaticNumber G = 3) :
    3*t ≤ S.card := by
  simpa using h.lower (p := 3) (q := 1) (by simpa using hχ) (by decide)

theorem atom_of_no_tight (f : Fold G Ω s) (a : V) (hχ : fracChromaticNumber G = 3)
    (hc : Fintype.card Ω = 3*s+1)
    (hn : ∀ S : Finset Ω, ∀ t, f.Part S t → 0 < t → S.card ≠ 3*t) : f.Atom := by
  have strict (S : Finset Ω) (t) (ht : f.Part S t) (hp : 0 < S.card) : 3*t < S.card := by
    by_cases h : 0 < t
    · exact (ht.lower_three hχ).lt_of_ne (hn S t ht h).symm
    · omega
  refine ⟨by omega,fun S t ht hp => ?_⟩
  have h := strict S t ht hp
  have hle := f.whole.mono ht (subset_univ _) a
  apply eq_of_subset_of_card_le (subset_univ _)
  by_contra! hlt
  have hc' : (univ \ S).card = Fintype.card Ω - S.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [card_univ] at hlt
  have hh := strict (univ \ S) _ (f.whole.sdiff ht (subset_univ _)) (by omega)
  omega

theorem atom_before_first (f : Fold G Ω s) (a : V) (hχ : fracChromaticNumber G = 3)
    (hc : Fintype.card Ω = 3*s+1) (hf : FirstFold G q) (hs : s < q) : f.Atom := by
  apply f.atom_of_no_tight a hχ hc
  intro S t ht hp he
  have hq : q ≤ t := hf.2.2 t hp ⟨S.card,ht.hasFold,by simp [hχ,he]⟩
  exact (Nat.not_le.mpr hs) (hq.trans (f.whole.mono ht (subset_univ _) a))

end FracDenom.Fold
