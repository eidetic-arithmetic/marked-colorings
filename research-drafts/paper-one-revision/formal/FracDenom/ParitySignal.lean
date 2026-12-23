/-
A scalar observation which is free at every larger budget.
Remove one full block at a time until the spare guarantee
applies. No eventual qualifier is needed in the price law.
-/
import FracDenom.ParityResidue

open SimpleGraph Finset
namespace FracDenom.Parity
open Tray

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S T : AddSubmonoid ℕ} {s n z w d B D g N : ℕ}

def Signal (S T : AddSubmonoid ℕ) (D g : ℕ) (G : SimpleGraph V) (x y : V) :=
  ∀ Q, Guard.Runs G x y (scalar S T) Q D g

theorem extend (h : Guard.Runs G x y (scalar S T) d D g)
    (hu : T ≤ S) (hd : 0 < d) (ht : d ∈ T) : Signal S T D g G x y := by
  intro Q
  refine ⟨h.distinct,h.missing,h.connected,h.degree,h.wide,h.lower,h.tight,?_⟩
  intro s hs hq
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro z hz
    by_cases hb : s ≤ d
    · exact h.spare s hs hb z hz
    let u := min z d
    have hv : pairCount G x y d (3*d) u := (h.tight _ _).mpr
      ⟨min_le_right ..,hu ht,fun _ => ht⟩
    have hw := ih (s-d) (by omega) (by omega) (by omega) (z-u) (by unfold u; omega)
    have he := Occurs.add hv hw
    rw [Nat.add_sub_of_le (by omega : d ≤ s),show 3*d+(3*(s-d)+1)=3*s+1 by omega] at he
    simpa only [pairCount,Pi.add_def,Nat.add_sub_of_le (show u ≤ z from min_le_left ..)] using he

theorem Signal.named (h : Signal S T D g G x y) [Fintype Ω] [DecidableEq Ω]
    {A B : Finset Ω} (ha : A.card = s) (hb : B.card = s) :
    PairSets G x y s A B ↔ 3*s ≤ Fintype.card Ω ∧
      (Fintype.card Ω = 3*s → scalar S T s (A ∩ B).card) := by
  by_cases hs : 0 < s
  · exact (h s).named hs le_rfl ha hb
  rw [show s = 0 by omega] at ha hb ⊢
  rw [card_eq_zero.mp ha,card_eq_zero.mp hb]
  simp only [inter_self,card_empty,mul_zero,Nat.zero_le,true_and]
  exact iff_of_true ⟨⟨fun _ => ∅,by simp,by simp⟩,rfl,rfl⟩
    (fun _ => ⟨le_rfl,S.zero_mem,fun _ => T.zero_mem⟩)

theorem Rows.signal (C : Rows S T) (hd : 0 < d) (ht : d ∈ T)
    (hb : ∀ r ∈ C.full, r ≤ B) (hc : ∀ r ∈ C.extra, r ≤ B)
    (hn : budgetN C.cost 1 B d ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Signal S T 90903 (girth N) G x y := by
  rw [← C.count,← Fintype.card_unit] at hn
  obtain ⟨V,i,j,P,hv,h⟩ := graph C.boxes (C.bound hb hc) hd hn
  have he := h.runs (A := ∅) (Set.notMem_empty ())
  rw [C.view] at he
  exact ⟨V,i,j,_,_,_,hv,extend he C.sub hd ht⟩

end FracDenom.Parity
