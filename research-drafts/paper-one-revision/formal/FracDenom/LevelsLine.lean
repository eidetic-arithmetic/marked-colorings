/-
A subadditive price attaining an integer line is finitely determined above by addition.
-/
import FracDenom.ErasureBlock
import FracDenom.AtomLaw

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

def Touch (c : ℕ) (f : ℕ → ℕ) := ∃ p > 0, f p = c*p

def Floor (c : ℕ) (f : ℕ → ℕ) := ∀ s, c*s ≤ f s

def Determined (f : ℕ → ℕ) (B : ℕ) :=
  ∀ h, PriceSeries h → (∀ s, 0 < s → s ≤ B → h s ≤ f s) → h ≤ f

theorem series (hf : Price f) : PriceSeries f := by
  obtain ⟨V,i,G,h⟩ := hf
  rw [← funext h]
  exact foldPrice.series G

theorem cheapest (f : ℕ → ℕ) (c p i : ℕ) :
    ∃ s, s % p = i % p ∧ ∀ t, t % p = i % p → f s-c*s ≤ f t-c*t := by
  classical
  have hh : ∃ n, ∃ j, j % p = i % p ∧ f j-c*j = n := ⟨_,i,rfl,rfl⟩
  obtain ⟨s,hs,he⟩ := Nat.find_spec hh
  refine ⟨s,hs,fun t ht => ?_⟩
  rw [he]
  exact Nat.find_min' hh ⟨t,ht,rfl⟩

theorem chosen (f : ℕ → ℕ) (c : ℕ) (hp : 0 < p) :
    ∃ B ≥ p, ∀ s ≥ B, ∃ i ≤ B, ∃ k, s = i+k*p ∧ f s-c*s ≥ f i-c*i := by
  choose r hr he using cheapest f c p
  let B := max p ((range p).sup r)
  refine ⟨B,le_max_left ..,fun s hs => ?_⟩
  have hh : r (s%p) ≤ B :=
    (le_sup (f := r) (mem_range.mpr (Nat.mod_lt s hp))).trans (le_max_right ..)
  have hu : r (s%p) ≡ s [MOD p] := (hr _).trans (Nat.mod_mod ..)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (hh.trans hs)).mp hu
  refine ⟨_,hh,k,?_,he _ s (Nat.mod_mod ..).symm⟩
  rw [mul_comm k,← hk,Nat.add_sub_of_le (hh.trans hs)]

end FracDenom.Levels
