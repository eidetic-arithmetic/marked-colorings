/-
Finite determination survives any finite edit. Without contact with the lower line, bounded edits are finite.
-/
import FracDenom.LevelsAttain

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

theorem from_step (hs : Erasure.Step h p) : Determined h (2*p) := by
  intro g hg hu s
  have hp := hs.pos
  change g s ≤ h s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases eq_zero_or_pos s with rfl|hl
    · rw [hg.zero,hs.zero]
    by_cases he : s ≤ 2*p
    · exact hu _ hl he
    have hh := (hg.add (s-p) p).trans (Nat.add_le_add
      (ih _ (by omega)) (hu p hp (by omega)))
    rwa [← hs.shift _ (by omega),Nat.sub_add_cancel (by omega : p ≤ s)] at hh

theorem finite_change (hf : Price f) (hs : PriceSeries h) (he : ∀ i ≥ B, h i = f i) :
    ∃ p > 0, Determined h p := by
  obtain ⟨p,hp,w⟩ := Erasure.choose_step hf B
  refine ⟨2*p,by omega,from_step (p := p) ⟨w.pos,hs.zero,?_⟩⟩
  intro i hi
  rw [he _ (by omega),he i (by omega),he p hp.le,w.shift _ hi]

theorem beyond (hf : Price f) (hl : Floor c f) (hu : ¬ Touch c f) (B : ℕ) :
    ∃ N, ∀ i ≥ N, c*i+B ≤ f i := by
  classical
  obtain ⟨V,j,G,he⟩ := hf
  obtain ⟨p,hp,ht,-⟩ := small_tight_fold G
  have hh : c*p+1 ≤ f p :=
    lt_of_le_of_ne (hl p) (fun e => hu ⟨p,hp,e.symm⟩)
  refine ⟨p*B,fun i hi => ?_⟩
  have hm := (foldPrice.series G).mult_le p i
  rw [mul_comm p i,foldPrice.mult ht,he,he] at hm
  have hk := (Nat.mul_le_mul_left i hh).trans hm
  rw [mul_add,mul_one,mul_left_comm i c p,mul_comm i p,← mul_assoc, mul_comm c p,mul_assoc] at hk
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_add]
  omega

end FracDenom.Levels
