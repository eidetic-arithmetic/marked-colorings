/-
Labels on the two sides of an edge. Evaluating a circulation
on them, up to one additive constant, recovers every coordinate.
-/
import FracDenom.SweepFlux

open Finset
namespace FracDenom.Sweep
noncomputable section
open Classical

variable {V E : Type} [Fintype E] {A : Arrows V E}

structure Bank (A : Arrows V E) where
  low : E → Label A
  high : E → Label A
  read : ∀ e w, high e w - low e w = w.val e

namespace Bank

variable (B : Bank A) {z : Label A} {e : E}

def jump (z : Label A) (e : E) : ℤ :=
  (if B.low e = z then 1 else 0) - (if B.high e = z then 1 else 0)

def labels := (univ : Finset (Label A)).filter fun z => ∃ e, B.jump z e ≠ 0

theorem occurs : z ∈ B.labels ↔ ∃ e, B.jump z e ≠ 0 := by simp [labels]

theorem both (h : B.low e ≠ B.high e) : B.low e ∈ B.labels ∧ B.high e ∈ B.labels :=
  ⟨B.occurs.mpr ⟨e,by simp [jump,h.symm]⟩,B.occurs.mpr ⟨e,by simp [jump,h]⟩⟩

theorem distinct {w u : Flow A} {a b : Bit}
    (h : ∀ z ∈ B.labels, z w - a = z u - b) : w = u := by
  apply Subtype.ext
  funext e
  rw [← B.read,← B.read]
  by_cases he : B.low e = B.high e
  · rw [he,sub_self,sub_self]
  obtain ⟨hl,hh⟩ := B.both he
  have hd := congrArg₂ (· - ·) (h _ hh) (h _ hl)
  rwa [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hd

theorem consume : Fintype.card (Flow A) ≤ 2 ^ (B.labels.card - 1) := by
  rcases B.labels.eq_empty_or_nonempty with h|⟨z,hz⟩
  · have he : Fintype.card (Flow A) ≤ 1 := Fintype.card_le_one_iff.mpr fun _ _ =>
      B.distinct (a := 0) (b := 0) (by simp [h])
    simpa [h] using he
  let T := B.labels.erase z
  let f (w : Flow A) (l : T) := l.val w - z w
  have hf : Function.Injective f := by
    intro w u he
    apply B.distinct (a := z w) (b := z u)
    intro l hl
    by_cases h : l = z
    · simp [h]
    exact congrFun he ⟨l,mem_erase.mpr ⟨h,hl⟩⟩
  have he := Fintype.card_le_of_injective _ hf
  simpa only [Fintype.card_fun,Bit,ZMod.card,Fintype.card_coe,T,card_erase_of_mem hz] using he

variable [Fintype V]

theorem rank_bound (o : V) :
    Fintype.card E ≤ (Fintype.card V - 1) + (B.labels.card - 1) := by
  have he := (supply A o).trans (Nat.mul_le_mul_left _ B.consume)
  rw [← Nat.pow_add] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

def edges (z : Label A) := univ.filter fun e => B.jump z e ≠ 0

omit [Fintype V] in
theorem used_twice :
    ∑ z ∈ B.labels, (B.edges z).card ≤ 2 * Fintype.card E := by
  simp only [edges,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : E, 2 := by
      refine sum_le_sum fun e _ => ?_
      rw [← card_filter]
      refine le_trans (card_le_card (show _ ⊆ ({B.low e,B.high e} : Finset _) from ?_))
        ((card_insert_le ..).trans (by simp))
      intro z hz
      have h := (mem_filter.mp hz).2
      simp only [mem_insert,mem_singleton,jump] at *
      by_contra! he
      simp [he.1.symm,he.2.symm] at h
    _ = _ := by simp [mul_comm]

theorem girth {g : ℕ} (o : V) (he : Fintype.card V ≤ Fintype.card E)
    (h : ∀ z ∈ B.labels, g ≤ (B.edges z).card) :
    g * (Fintype.card E + 2 - Fintype.card V) ≤ 2 * Fintype.card E := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hr := B.rank_bound o
  calc
    _ ≤ g * B.labels.card := Nat.mul_le_mul_left _ (by omega)
    _ = ∑ _ ∈ B.labels, g := by simp [mul_comm]
    _ ≤ _ := (sum_le_sum h).trans B.used_twice

end Bank
end
end FracDenom.Sweep
