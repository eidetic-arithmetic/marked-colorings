/-
At a first tight fold the preceding test has a strict descent obstruction only at three.
-/
import FracDenom.IntegerLineThreshold
import FracDenom.AtomValues

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}
open Swing Interpolation
variable {q h d L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {T : AddSubmonoid ℕ}

structure FirstTight (c : ℕ) (f : ℕ → ℕ) (d : ℕ) : Prop where
  pos : 0 < d
  cost : f d = c*d
  floor : ∀ i, c*i ≤ f i
  least : ∀ i, 0 < i → f i = c*i → d ≤ i

theorem input (hu : Universal f E) (ht : t ∈ E) : ∃ k, Low.Input f k t := by
  obtain ⟨hp,hf,hr⟩ := (Low.criterion ..).mp hu
  obtain ⟨k,hk⟩ := Low.exists_scale hf hp
  exact ⟨k,hk,hr _ ht⟩

theorem FirstTight.rise (a : FirstTight c f d) (hu : Universal f E) (ht : t ∈ E)
    (he : t < d) (hc : c = 3) : t+1 < d := by
  obtain ⟨k,hk⟩ := input hu ht
  have hv := (Descent.strict hk).1
  have hl : c*t < f t := lt_of_le_of_ne (a.floor t) (fun e => he.not_ge (a.least _ hk.pos_fold e.symm))
  by_contra! hn
  have hf := a.cost
  rw [show d = t+1 by omega] at hf
  subst c
  omega

theorem FirstTight.limit (a : FirstTight c f d) (hu : Universal f (Icc 1 L)) :
    L < 2*d ∧ (c = 3 → 1 < d → L+1 < d) := by
  refine ⟨?_,fun hc hd => ?_⟩
  · have h := (Low.criterion ..).mp hu
    apply hu.double a.pos
    have hf := h.2.1.subadd d d
    have hl := a.floor (d+d)
    rw [mul_add,← a.cost] at hl
    rw [two_mul,two_mul]
    exact le_antisymm hf hl
  by_contra! hn
  have := a.rise hu (mem_Icc.mpr ⟨show 1 ≤ d-1 by omega,by omega⟩) (by omega) hc
  omega

theorem FirstTight.early (a : FirstTight c f d) (hc : 3 ≤ c) (hf : Price f)
    (ht : 0 < t) (hl : t < d) (he : f t = c*t+1) (hr : c = 3 → t+1 < d) :
    Erasure.Gap f t := by
  refine gap_before hc hf a.floor ht he (fun i hi hu => hl.trans_le (a.least _ hi hu)) ?_
  exact fun e h => (hr e).not_ge (a.least _ (Nat.succ_pos _) h)

theorem base_first (a : Atoms.First T d) (c : ℕ) : FirstTight c (Atoms.base c T) d := by
  refine ⟨a.pos,by simp [Atoms.base,Atoms.gap_iff.mpr a.mem],fun s => Nat.le_add_right _ _,?_⟩
  intro i hi he
  apply a.least i hi
  exact Atoms.gap_iff.mp (by unfold Atoms.base at he; omega)

end FracDenom.IntegerLine
