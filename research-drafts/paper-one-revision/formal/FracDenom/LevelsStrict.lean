/-
Strict subadditivity detects exactly the independent folds below the top level.
-/
import FracDenom.LevelsStrip
import FracDenom.LowCriterion

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

def Strict (f : ℕ → ℕ) (t : ℕ) :=
  0 < t ∧ ∀ a b : ℕ, 0 < a → 0 < b → t = a+b → f t < f a+f b

theorem bump_series (hf : PriceSeries f) (ht : Strict f t) : PriceSeries (bump f t) := by
  have hh := ht.1
  have hz : bump f t 0 = 0 := by simp [bump,hh.ne,hf.zero]
  refine ⟨hz,fun a b => ?_⟩
  rcases eq_zero_or_pos a with rfl|ha
  · simp [hz]
  rcases eq_zero_or_pos b with rfl|hb
  · simp [hz]
  by_cases he : a+b=t
  · have := ht.2 a b ha hb he.symm
    rw [he]
    unfold bump
    split_ifs <;> omega
  have := hf.add a b
  simp only [bump,ite_eq_right he,add_zero]
  split_ifs <;> omega

theorem increase (hc : 3 ≤ c) (hf : Price f) (hl : Floor c f)
    (hu : f t < c*t+(c-2)) : Price (bump f t) ↔ Strict f t := by
  refine ⟨fun h => ⟨?_,fun _ _ ha hb he => raised h ha hb he⟩,fun ht => ?_⟩
  · by_contra! he
    have hh := (series h).zero
    simp [bump,show t=0 by omega] at hh
  have he : Edit c f (bump f t) := by
    refine ⟨hf,hl,fun _ => Nat.le_add_right ..,?_⟩
    intro s h
    by_cases hs : s = t
    · simp [bump,hs]
      omega
    simp [bump,hs] at h
  exact (finite hc he (B := t+1) fun i hi => by simp [bump,show i ≠ t by omega]).mpr
    (bump_series (series hf) ht)

theorem independent (hc : 3 ≤ c) (hf : Price f) (hl : Floor c f)
    (hu : ∀ t ∈ E, f t < c*t+(c-2)) :
    Universal f E ↔ ∀ t ∈ E, Strict f t := by
  have hh : 3 ≤ f 1 := hc.trans (by simpa using hl 1)
  rw [Low.criterion]
  exact ⟨fun h t ht => (increase hc hf hl (hu t ht)).mp (h.2.2 t ht),
    fun h => ⟨hh,hf,fun t ht => (increase hc hf hl (hu t ht)).mpr (h t ht)⟩⟩

end FracDenom.Levels
