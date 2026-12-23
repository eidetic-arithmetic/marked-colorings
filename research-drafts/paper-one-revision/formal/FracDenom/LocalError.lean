/-
A separate tolerance for each original clause and each comparison.
No transitive closure of the equations is needed in the hypothesis.
-/
import FracDenom.TrialPack

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors
noncomputable section
open Classical

variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {Y : Sys W C E} {s d : ℕ} {σ : Fin s → W → Bool}

def violations (Y : Sys W C E) (σ : Fin s → W → Bool) (c : C) :=
  univ.filter fun j => ¬ ∃! i, Holds (σ j) (Y.lit c i)

def LocalError (Y : Sys W C E) (σ : Fin s → W → Bool) (d : ℕ) : Prop :=
  (∀ c, (violations Y σ c).card ≤ d) ∧
  ∀ e, freq σ (Y.eqn e).1 ≤ freq σ (Y.eqn e).2 + d ∧
    freq σ (Y.eqn e).2 ≤ freq σ (Y.eqn e).1 + d

lemma LocalError.zero : LocalError Y σ 0 ↔ Batch Y σ := by
  constructor
  · rintro ⟨hc,he⟩
    refine ⟨fun j c => ?_,fun e => le_antisymm (he e).1 (he e).2⟩
    by_contra h
    have hj : j ∈ violations Y σ c := mem_filter.mpr ⟨mem_univ _,h⟩
    exact (hc c).not_gt (card_pos.mpr ⟨j,hj⟩)
  · rintro ⟨hc,he⟩
    refine ⟨fun c => ?_,fun e => by simp [he]⟩
    have hz : violations Y σ c = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun j hj => (mem_filter.mp hj).2 (hc j c)
    simp [hz]

lemma LocalError.bad (h : LocalError Y σ d) :
    (univ.filter fun j => ¬ Y.Ok (σ j)).card ≤ Fintype.card C * d := by
  have hs : (univ.filter fun j => ¬ Y.Ok (σ j)) ⊆ univ.biUnion (violations Y σ) := by
    intro j hj
    have hn := (mem_filter.mp hj).2
    unfold Sys.Ok at hn
    obtain ⟨c,hc⟩ := not_forall.mp hn
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  simpa using (card_le_card hs).trans
    (card_biUnion_le_card_mul univ (violations Y σ) d (fun c _ => h.1 c))

/-- Every integer cut separating two counts in the same class must
be crossed by a listed equality. Charge it to the larger endpoint. -/
lemma local_spread (f : W → ℕ) (he : ∀ e, f (Y.eqn e).1 ≤ f (Y.eqn e).2 + d ∧
    f (Y.eqn e).2 ≤ f (Y.eqn e).1 + d)
    {u v : W} (huv : rep Y u = rep Y v) :
    f u ≤ f v + Fintype.card W * d := by
  let T w := Ico (f w - d) (f w)
  have hs : Ico (f v) (f u) ⊆ univ.biUnion T := by
    intro k hk
    obtain ⟨hv,hu⟩ := mem_Ico.mp hk
    by_contra hn
    have no (w) : ¬ (f w - d ≤ k ∧ k < f w) :=
      fun h => hn (mem_biUnion.mpr ⟨w,mem_univ _,mem_Ico.mpr h⟩)
    let p (w) := f w ≤ k
    have hp (e) : p (Y.eqn e).1 = p (Y.eqn e).2 := by
      have := he e
      have := no (Y.eqn e).1
      have := no (Y.eqn e).2
      unfold p
      apply propext; omega
    have hpv : p u = p v :=
      (rep_value Y p hp u).symm.trans ((congrArg p huv).trans (rep_value Y p hp v))
    exact hu.not_ge (hpv.symm ▸ (show p v from hv) : p u)
  have hh := (card_le_card hs).trans (card_biUnion_le_card_mul univ T d fun w _ => by
    unfold T; rw [Nat.card_Ico]
    omega)
  rwa [Nat.card_Ico,card_univ,Nat.sub_le_iff_le_add'] at hh

def window (n c d : ℕ) := (n+c+1)*d

lemma LocalError.almost (h : LocalError Y σ d) :
    Almost Y σ (window (Fintype.card W) (Fintype.card C) d) := by
  unfold window
  refine ⟨h.bad.trans (Nat.mul_le_mul_right d (by omega)),fun u v he => ?_⟩
  exact (local_spread (freq σ) h.2 he).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right d (by omega)) _)

end
end FracDenom.Direct
