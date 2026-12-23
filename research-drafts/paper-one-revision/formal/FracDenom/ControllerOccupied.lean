/-
Repetition in a column of the distinguished position is controlled by the occupied rows.
-/
import FracDenom.ControllerArray

open Finset
namespace FracDenom.Controller

open Witness Merger Majority
open scoped Classical
variable {X I : Type} [Fintype I]
variable {M : Marks X I} {U : Finset X}
variable {x y : X} {v w : X → I} {i j k : I} {f : Frame X I}

variable (r : Design U x M)


include r

theorem Design.members (f : Frame X I) (i j : I) (z : M.src) :
    z ∈ present M (mix f {x} i j) ↔ place M f z = j := by
  have d := (mem_erase.mp (r.region z.property)).1
  simp only [place,loc,Equiv.symm_apply_eq,mix,present,mem_filter,mem_univ,true_and,
    mem_singleton,d,↓reduceIte]
  exact eq_comm

theorem Design.different (f : Frame X I) (i : I) (h : j ≠ k) :
    ∀ z ∈ M.src, mix f {x} i j z ≠ mix f {x} i k z := by
  intro z hz
  have d := (mem_erase.mp (r.region hz)).1
  simpa [mix,d] using (f z).injective.ne h

theorem Design.any (h : ¬ SameRow M f) (i : I) :
    ∃ j k, j ≠ k ∧ (present M (mix f {x} i j)).Nonempty ∧
      (present M (mix f {x} i k)).Nonempty := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < M.src.card by have := r.width; omega)
  have : ∃ y ∈ M.src, place M f y ≠ place M f z := by
    by_contra! n
    exact h ⟨_,n⟩
  obtain ⟨y,hy,e⟩ := this
  exact ⟨_,_,e,⟨⟨y,hy⟩,(r.members ..).mpr rfl⟩,⟨⟨z,hz⟩,(r.members ..).mpr rfl⟩⟩

theorem Design.varied (i : I) (e : j ≠ k) (a : (present M (mix f {x} i j)).Nonempty)
    (b : (present M (mix f {x} i k)).Nonempty) : ¬ SameRow M f := by
  rintro ⟨l,hl⟩
  obtain ⟨z,hz⟩ := a
  obtain ⟨y,hy⟩ := b
  have u := (r.members _ _ _ z).mp hz
  have v := (r.members _ _ _ y).mp hy
  exact e (u.symm.trans ((hl _ z.property).trans ((hl _ y.property).symm.trans v)))

theorem Design.request (i : I) (a : (present M (mix f {x} i j)).Nonempty)
    (b : (present M (mix f {x} i k)).Nonempty) (e : j ≠ k) :
    supply M r.a r.b (mix f {x} i j x) (present M (mix f {x} i j)) = {f x i} := by
  rw [supply_only a (several (r.different f i e)).2 b]
  simp [mix]

end FracDenom.Controller
