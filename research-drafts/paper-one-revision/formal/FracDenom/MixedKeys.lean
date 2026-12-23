/-
Absorb all the switch endpoints into a single histogram.
A setting is available on a sum just when it is available on
both summands. A spare site handles empty interfaces.
-/
import FracDenom.MixedProject

open Finset SimpleGraph
namespace FracDenom.Mixed
open Tables
open Interpolation (Sites Palette decoded)

abbrev Board (I J : Type) := Option (Sites I J)
def site {I J : Type} (i : I) : Board I J := some (.inl i)

variable {I J : Type} {p k s t n : ℕ} {A : Finset J}
    {x y : Record (Board I J)}

def clear (z : Record (Board I J)) (A : Finset J) :=
  ∀ j ∈ A, ∀ w, z.2 w ≠ 0 → w (some (.inr (j,false))) → ¬w (some (.inr (j,true)))

theorem both (h : clear (x+y) A) : clear x A ∧ clear y A := by
  constructor
  · intro j hj w hw
    exact h j hj w (show x.2 w + y.2 w ≠ 0 by omega)
  intro j hj w hw
  exact h j hj w (show x.2 w + y.2 w ≠ 0 by omega)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem detect (X : Board I J → Palette n s) :
    clear (t,data (fun i => (X i).val)) A ↔ A ⊆ decoded (X ∘ some) := by
  unfold clear
  simp only [ordinary,subset_iff,Interpolation.read,Function.comp_apply]

def joint (p k : ℕ) (D : Family J I) : AddSubmonoid (Record (Board I J)) where
  carrier := {z | Valid p k z ∧ ∀ A, clear z A → projection site z ∈ D A}
  zero_mem' := ⟨(unrestricted _).mp (AddSubmonoid.zero_mem _),fun A _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨(unrestricted _).mp (AddSubmonoid.add_mem _
      ((unrestricted _).mpr hx.1) ((unrestricted _).mpr hy.1)),fun A h => ?_⟩
    rw [map_add]
    exact (D A).add_mem (hx.2 A (both h).1) (hy.2 A (both h).2)

variable {D : Family J I}

theorem covers (hm : Antitone D) (he : Directions p k (D univ)) :
    Directions p k (joint p k D) := by
  intro z hz
  obtain ⟨d,hd,h⟩ := he _ (valid (site (J := J)) hz)
  refine ⟨d,hd,(unrestricted _).mp (AddSubmonoid.nsmul_mem _ ((unrestricted _).mpr hz) d),
    fun A _ => hm (subset_univ A) ?_⟩
  rwa [map_nsmul]

theorem read (hm : Antitone D) (X : Board I J → Palette n s)
    (hs : s = k*t) (hn : n = p*t) :
    (t, data fun i => (X i).val) ∈ joint p k D ↔
      (t, data fun i => (X (site i)).val) ∈ D (decoded (X ∘ some)) := by
  let Y := fun i => (X i).val
  have hw : projection site (t,data Y) = (t,data fun i => (X (site i)).val) := project site Y
  constructor
  · intro h
    rw [← hw]
    exact h.2 _ ((detect X).mpr Subset.rfl)
  intro h
  have hv : Valid p k (t,data Y) :=
    ⟨(data_total Y).trans ((Fintype.card_fin _).trans hn),
      fun i => (data_count Y i).trans ((X i).property.trans hs)⟩
  refine ⟨hv,fun A hA => hm ((detect X).mp hA) ?_⟩
  rwa [hw]

end FracDenom.Mixed
