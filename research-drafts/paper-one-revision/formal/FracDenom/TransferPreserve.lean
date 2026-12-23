/-
Splice the baseline past all the earlier splices. Pointwise maxima give both directions for every upward change.
-/
import FracDenom.TransferFinite
import FracDenom.LowCriterion

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}

structure Same (L : ℕ) (h u : ℕ → ℕ) : Prop where
  initial : ∀ s ≤ L, u s = h s
  change : ∀ a, Early L a → (Price (h+a) ↔ Price (u+a))

theorem recover (hh : Price h) (w : Approx f h L u)
    (ha : Early L a) (hv : Price (u+a)) : Price (h+a) := by
  convert hh.maximum hv using 1
  funext s
  simp only [Pi.add_apply]
  by_cases e : s ≤ L
  · simp [w.initial s e]
  rw [ha s (by omega),add_zero,add_zero,max_eq_left (w.high _)]

theorem overlay (hB : L ≤ B) (hu : Approx f h B u) (ha : Early L a)
    (hv : Approx f (h+a) L v) (he : ∀ s ≥ B, v s = f s) : Price (u+a) := by
  convert hu.price.maximum hv.price using 1
  funext s
  simp only [Pi.add_apply]
  by_cases e : s ≤ L
  · rw [hu.initial s (e.trans hB),hv.initial s e,Pi.add_apply,max_eq_right (Nat.le_add_right ..)]
  rw [ha s (by omega),add_zero]
  apply (max_eq_left _).symm
  rcases le_or_gt s B with hl|hl
  · rw [hu.initial s hl]
    simpa [ha s (by omega)] using hv.high s
  rw [he s hl.le]
  exact hu.low _

theorem preserve (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h) (he : f ≤ h) (L : ℕ) :
    ∃ u, Approx f h L u ∧ Same L h u := by
  obtain ⟨B,hB,hv⟩ := first_stage hf hp he L
  obtain ⟨u,hu⟩ := splice hf hp hh he B
  have hw : Approx f h L u :=
    ⟨hu.price,hu.low,hu.high,fun s hs => hu.initial s (hs.trans hB),hu.last⟩
  refine ⟨u,hw,hw.initial,fun a ha => ⟨fun w => ?_,recover hh hw ha⟩⟩
  obtain ⟨v,w,hv⟩ := hv a ⟨ha,w⟩
  exact overlay hB hu ha w hv

theorem Same.edits_eq (h₁ : Same L h u) : edits L h = edits L u := by
  ext a
  exact and_congr_right (h₁.change a)

theorem Same.unit (w : Same L h u) (ht : t ≤ L) :
    Price (bump h t) ↔ Price (bump u t) :=
  w.change (fun i => if i = t then 1 else 0)
    (fun i hi => ite_eq_right (show i ≠ t by omega))

theorem Same.tests (w : Same L h u) (hu : Price u) (hh : Price h) (hl : 0 < L)
    (he : ∀ t ∈ E, t ≤ L) : Universal h E ↔ Universal u E := by
  rw [Low.criterion,Low.criterion,w.initial 1 hl]
  exact and_congr_right fun _ => and_congr (iff_of_true hh hu)
    (forall_congr' fun t => forall_congr' fun ht => w.unit (he t ht))

end FracDenom.Transfer
