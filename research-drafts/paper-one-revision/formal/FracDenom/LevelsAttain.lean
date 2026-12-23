/-
A graph price at bounded distance from the line touches it, and touching gives bounded excess.
-/
import FracDenom.LevelsLine

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

theorem small (hs : PriceSeries h) (hp : 0 < p) (he : h p ≤ c*p) :
    ∃ B, ∀ s, h s ≤ c*s+B := by
  refine ⟨(range p).sup h,fun s => ?_⟩
  have hu := hs.add (s%p) (s/p*p)
  rw [Nat.mod_add_div' s p] at hu
  have hq := (hs.mult_le (s/p) p).trans (Nat.mul_le_mul_left _ he)
  rw [mul_left_comm] at hq
  have hh := Nat.mul_le_mul_left c (Nat.div_mul_le_self s p)
  have hl := le_sup (f := h) (mem_range.mpr (Nat.mod_lt s hp))
  omega

theorem from_touch (hs : PriceSeries f) (hf : Floor c f) (hp : Touch c f) :
    ∃ B > 0, Determined f B := by
  obtain ⟨p,hp,he⟩ := hp
  obtain ⟨B,hb,hh⟩ := chosen f c hp
  refine ⟨B,by omega,fun g hg hu s => ?_⟩
  have hle (i : ℕ) (hi : i ≤ B) : g i ≤ f i := by
    rcases eq_zero_or_pos i with rfl|h
    · rw [hs.zero,hg.zero]
    exact hu i h hi
  rcases le_total s B with h|h
  · exact hle s h
  obtain ⟨i,hi,k,hk,hm⟩ := hh s h
  have hk' := (hg.add i (k*p)).trans <| Nat.add_le_add (hle i hi)
    ((hg.mult_le k p).trans (Nat.mul_le_mul_left _ (hle _ hb)))
  rw [he,mul_left_comm k,← hk] at hk'
  have hh' : c*s = c*i+c*(k*p) := by rw [hk,mul_add]
  have := hf s
  have := hf i
  exact hk'.trans (by omega)

theorem touch_of_bound (hf : Price f) (hl : Floor c f) (hu : ∀ s, f s ≤ c*s+B) :
    Touch c f := by
  classical
  obtain ⟨V,i,G,he⟩ := hf
  obtain ⟨p,hp,ht,-⟩ := small_tight_fold G
  refine ⟨p,hp,le_antisymm ?_ (hl _)⟩
  have hh := hu ((B+1)*p)
  rw [← he,foldPrice.mult ht,he,mul_left_comm] at hh
  by_contra! hn
  have hk := Nat.mul_le_mul_left (B+1) (show c*p+1 ≤ f p by omega)
  rw [mul_add,mul_one] at hk
  omega

end FracDenom.Levels
