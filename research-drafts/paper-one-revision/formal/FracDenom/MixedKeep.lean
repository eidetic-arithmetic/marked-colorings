/-
Permit all histograms on the surviving tight folds, and none on
the rejected grades. Any antitone family of nonzero additive
submonoids can be kept. No loose fold changes.
-/
import FracDenom.MixedCriterion

open Finset SimpleGraph
namespace FracDenom.Mixed
open Tables Low
open Interpolation (Policy)

variable {p k s d : ℕ} {f : ℕ → ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {U : Finset J → AddSubmonoid ℕ}

def grades (p k : ℕ) (I : Type) [Fintype I] [DecidableEq I] (T : AddSubmonoid ℕ) :
    AddSubmonoid (Record I) where
  carrier := {z | Valid p k z ∧ k*z.1 ∈ T}
  zero_mem' := ⟨(unrestricted _).mp (AddSubmonoid.zero_mem _),by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(unrestricted _).mp (AddSubmonoid.add_mem _
      ((unrestricted _).mpr hx.1) ((unrestricted _).mpr hy.1)),
      by rw [Prod.fst_add,mul_add]; exact T.add_mem hx.2 hy.2⟩

theorem all_grades (h : 0 < d) {T : AddSubmonoid ℕ} (hd : d ∈ T) :
    Directions p k (grades p k I T) := by
  intro z hz
  refine ⟨d,h,(unrestricted _).mp (AddSubmonoid.nsmul_mem _ ((unrestricted _).mpr hz) _),?_⟩
  rw [Prod.smul_fst,smul_eq_mul,mul_left_comm,mul_comm d]
  simpa using T.nsmul_mem hd (k*z.1)

def kept (h : Base f p k) (U : Finset J → AddSubmonoid ℕ) (I : Type) : Policy f I J :=
  fun A s _ => s ∈ h.tight → s ∈ U A

theorem keep (h : Base f p k) (hu : Antitone U)
    (hd : 0 < d) (he : d ∈ U univ) (I : Type) [Fintype I] :
    Program f (kept h U I) := by
  classical
  let D : Family J I := fun A => grades p k I (U A)
  let R : Policy f I J := fun _ _ _ => True
  have hm : Antitone D := fun _ _ hab _ hz => ⟨hz.1,hu hab hz.2⟩
  have eq : kept h U I = policy p k D ∅ R := by
    funext A s X
    apply propext
    refine ⟨fun hx => ⟨fun _ => trivial,?_⟩,?_⟩
    · intro t ht hn
      exact ⟨⟨(data_total (lists X)).trans ((Fintype.card_fin _).trans hn),
        fun i => (data_count (lists X) i).trans ((X i).property.trans ht)⟩,
        ht ▸ (hx (h.grid.mpr ⟨t,ht,hn⟩))⟩
    intro hx hs
    obtain ⟨t,rfl,ht⟩ := h.grid.mp hs
    exact (hx.2 t rfl ht).2
  rw [eq]
  exact build h.toRatio h.price h.floor hm (all_grades hd he) (by simp)
    (by simp [Interpolation.Coherent])

end FracDenom.Mixed
