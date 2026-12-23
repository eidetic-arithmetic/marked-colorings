/-
The integer obstruction. An odd fold contains at least one full
sample, and at the first possible odd fold there is no remainder.
-/
import FracDenom.SoloRule

open Finset
namespace FracDenom.Solo
open Branch
open Guard (active extra spare target aux control)

variable {X : Type} {s q : ℕ} {b : X} {L : Book X}

def Closed (X : Type) (c : Bool) : Set (Alphabet X) :=
  if c then {target false} else ∅

def Table (q : ℕ) (c : Bool) : ℕ → ℕ → Prop := fun s z =>
  z ≤ s ∧ (s%2 = 0 ∨ q ≤ s) ∧ (c = true → s = q → 0 < z)

theorem guard_iff (σ : Fin s → Word X) {t : ℕ} (τ : Fin t → X → Bool)
    (hv : tally σ extra = 0) (ht : t = tally σ active)
    (he : ∀ p, tally τ p = tally σ (fun a => active a ∧ p (a ∘ control))) :
    (∀ i, Guard.guard Bool (L.row i) s σ) ↔ L.Good τ := by
  have hn := tally_not σ active
  change _ ↔ ∀ i, t ≤ ∑ j, tally τ (hit ((L.row i).body j))
  apply forall_congr'
  intro i
  simp only [Guard.guard,hv,add_zero,Guard.select_hit,he]
  have h (m : ℕ) : s ≤ tally σ (fun a => ¬ active a)+m ↔ t ≤ m := by omega
  exact h _

theorem Timer.pos (h : Timer L b q) : 0 < q := by have := h.odd; omega

theorem Timer.read (h : Timer L b q) (c : Bool) (σ : Fin s → Word X)
    (hσ : RuleAt L b s σ) (hz : Silent (insert (aux 1) (Closed X c)) σ) :
    Table q c s (univ.filter fun i => σ i (target true) = true).card := by
  have hv : tally σ extra = 0 :=
    Guard.none fun i => by rw [extra,hz _ (Set.mem_insert _ _) i]; decide
  obtain ⟨τ,he⟩ := Guard.sublist σ
  have hg := (guard_iff σ τ hv rfl he).mp hσ.1
  have hm := h.exact _ _ hg
  rw [he] at hm
  change q*tally σ (tick b) = _ at hm
  have hd := parts σ
  have hn := tally_not σ active
  obtain ⟨_,h₁,h₂,h₃⟩ := hσ
  have hp := h.pos
  have hf : ¬ s%2 = 0 → 0 < tally σ (tick b) := by
    intro ho
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at hm
    omega
  refine ⟨by simpa using card_le_univ (univ.filter fun i => σ i (target true) = true),?_,?_⟩
  · refine or_iff_not_imp_left.mpr fun hn' => ?_
    have := Nat.le_mul_of_pos_right q (hf hn')
    omega
  · rintro rfl rfl
    have hy : tally σ (visible false) = 0 := Guard.none fun i => by
      rw [visible,hz _ (by simp [Closed]) i]; decide
    have hx : tally σ (visible true) = (univ.filter fun i => σ i (target true) = true).card :=
      by unfold tally visible; congr 2
    have ht := hf (by have := h.odd; omega)
    have := Nat.le_mul_of_pos_right s ht
    omega

end FracDenom.Solo
