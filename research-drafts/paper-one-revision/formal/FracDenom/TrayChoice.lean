/-
Select one label by two lists of indicators. An arbitrary
injection is allowed, so the number of labels need not be square.
-/
import FracDenom.TrayMask

open Finset
namespace FracDenom.Tray
open Branch
noncomputable section
open Classical

variable {I W : Type} {s b : ℕ} (p q : Fin b → W) (e : I ↪ Fin b × Fin b)

def address (i : I) := gate (p (e i).1) (q (e i).2)

def one (p : Fin b → W) : Rule W := fun _ σ => ∀ x, ∃! j, σ x (p j) = true

def assigned : Rule W := fun s σ =>
  one p s σ ∧ one q s σ ∧ ∀ x, ∃ i, address p q e i (σ x)

variable {p q e} {σ : Fin s → W → Bool}

theorem unique {i j : I} {x : Fin s} (h : one p s σ) (k : one q s σ)
    (a : address p q e i (σ x)) (c : address p q e j (σ x)) : i = j :=
  e.injective (Prod.ext ((h x).unique a.1 c.1) ((k x).unique a.2 c.2))

variable [Fintype I]

theorem total (h : assigned p q e s σ) (P : Test W) :
    ∑ i, tally σ (fun a => address p q e i a ∧ P a) = tally σ P := by
  simp_rw [tally_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨i,hi⟩ := h.2.2 x
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    exact ite_eq_right fun a => hj (unique h.1 h.2.1 a.1 hi)
  · simp

theorem sum_length (h : assigned p q e s σ) :
    ∑ i, tally σ (address p q e i) = s := by
  simpa [tally] using total h (fun _ => True)

variable (p q e)

def addressCost (b k : ℕ) := oneCost 2 b + (oneCost 2 b + sumCost 2 k)

theorem compile_addresses : Compiles 8 (addressCost b (Fintype.card I)) (assigned p q e) := by
  have hl (i : I) : Local 2 (address p q e i) := (variable_bit _ _).and (variable_bit _ _)
  have hh := local_sum (address p q e) hl
  have ha := exactly_one p (by decide : 2 ≤ 2)
  have hb := exactly_one q (by decide : 2 ≤ 2)
  rw [Fintype.card_fin] at ha hb
  refine ((ha.both (hb.both hh)).weaken (by decide : 2 ≤ 8) le_rfl).iff ?_
  intro s σ
  refine and_congr_right fun h => and_congr_right fun k => ?_
  constructor
  · intro ht
    apply (tally_all σ (fun a => ∃ i, address p q e i a)).mp
    apply ht.trans
    simp_rw [tally_sum]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    by_cases he : ∃ i, address p q e i (σ x)
    · rw [ite_eq_left he]
      obtain ⟨i,hi⟩ := he
      rw [sum_eq_single i]
      · rw [ite_eq_left hi]
      · exact fun j _ hj => ite_eq_right (fun a => hj (unique h k a hi))
      · simp
    · rw [sum_eq_zero (fun i _ => ite_eq_right fun a => he ⟨i,a⟩)]
      exact Nat.zero_le _
  · intro h'
    exact (sum_length (p := p) (q := q) (e := e) (σ := σ) ⟨h,k,h'⟩).ge

end
end FracDenom.Tray
