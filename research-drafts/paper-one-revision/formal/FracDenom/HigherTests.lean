/-
Strict splitting and a third name at the successor characterize independent tables.
-/
import FracDenom.HigherStrip

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

theorem bump_rise (a : Rise f) : Rise (bump f t) ↔ f t+3 ≤ f (t+1) := by
  constructor
  · intro z
    simpa [bump,add_assoc] using z t
  intro e s
  by_cases n : s = t
  · subst s
    simpa [bump,add_assoc] using e
  have := a s
  simp only [bump,ite_eq_right n,add_zero]
  omega

theorem increase (hc : 3 ≤ c) (hf : Price f) (hl : Floor c f) (hu : f t ≤ c*t+(c-2)) :
    Price (bump f t) ↔ Strict f t ∧ f t+3 ≤ f (t+1) := by
  have a : Band c f (bump f t) := by
    refine ⟨hf,hl,fun _ => Nat.le_add_right ..,?_⟩
    intro s w
    by_cases h : s = t
    · subst s
      simp [bump]
      omega
    simp [bump,h] at w
  rw [a.finite hc (B:=t+1) (fun i hi => by simp [bump,show i ≠ t by omega]),
    bump_rise (rising hc hf hl)]
  refine and_congr_left' ⟨?_,bump_series (series hf)⟩
  intro y
  refine ⟨?_,?_⟩
  · by_contra! ht
    have := y.zero
    simp [bump,show t=0 by omega] at this
  intro i j hi hj he
  have := y.add i j
  rw [← he] at this
  simp only [bump,ite_true,show i≠t by omega,show j≠t by omega,ite_false,add_zero] at this
  exact this

theorem independent (hc : 3 ≤ c) (hf : Price f) (hl : Floor c f)
    (hu : ∀ t ∈ E, f t ≤ c*t+(c-2)) :
    Universal f E ↔ ∀ t ∈ E, Strict f t ∧ f t+3 ≤ f (t+1) := by
  have hh : 3 ≤ f 1 := hc.trans (by simpa using hl 1)
  rw [Low.criterion]
  exact ⟨fun h t ht => (Higher.increase hc hf hl (hu t ht)).mp (h.2.2 t ht),
    fun h => ⟨hh,hf,fun t ht => (Higher.increase hc hf hl (hu t ht)).mpr (h t ht)⟩⟩

theorem matching {X J : Type} [Fintype X] [Fintype J]
    (hc : 3 ≤ c) (hf : Price f) (hl : Floor c f) (hu : ∀ t ∈ E, f t ≤ c*t+(c-2))
    (he : ∀ t ∈ E, Strict f t ∧ f t+3 ≤ f (t+1)) (R : Policy f X J) :
    Realizes f E R ↔ Coherent E R := (Higher.independent hc hf hl hu).mpr he _ _ R

end FracDenom.Higher
