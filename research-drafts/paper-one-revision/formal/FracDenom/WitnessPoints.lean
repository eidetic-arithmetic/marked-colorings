/-
A point is tested by its marked entries alone whenever it fits a mixture of two rows.
-/
import FracDenom.WitnessFit

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


noncomputable def support (A : X → Option I) := (univ : Finset X).filter fun x => A x ≠ none

noncomputable def held (A : X → Option I) (v : X → I) :=
  (univ : Finset X).filter fun x => A x = some (v x)

noncomputable def pile (A : X → Option I) (f : Frame X I) (i : I) := held A (row f i)

variable {A : X → Option I} {v : X → I}

@[simp] theorem mem_support : x ∈ support A ↔ A x ≠ none := by simp [support]

@[simp] theorem mem_held : x ∈ held A v ↔ A x = some (v x) := by simp [held]

@[simp] theorem mem_pile : x ∈ pile (marks W f) f i ↔ tag W f {x} = some i := by
  simp [pile,row,marked]

theorem held_sub (A : X → Option I) (v : X → I) : held A v ⊆ support A := by
  intro x hx
  rw [mem_support,mem_held.mp hx]
  simp

theorem in_pile (f : Frame X I) (h : x ∈ support A) : ∃ i, x ∈ pile A f i := by
  cases he : A x with
  | none => exact (mem_support.mp h he).elim
  | some i => exact ⟨(f x).symm i, by simp [pile,row,he]⟩

theorem exclusive (h : x ∈ pile A f i) (g : x ∈ pile A f j) : i=j :=
  (f x).injective (Option.some.inj ((mem_held.mp h).symm.trans (mem_held.mp g)))

variable [Fintype I]

theorem Low.point (p : Low L W m f) (h : i ≠ j) (S : Finset X)
    (e : ∀ x, x ∈ held (marks W f) v ↔
      if x ∈ S then tag W f {x} = some i else tag W f {x} = some j) :
    if Hit (tag W f S) i j then L v = m+1 else L v ≤ m := by
  let u (x : X) := if x ∈ S then i else j
  have hf : ∀ x, tag W f {x} = some (u x) ↔ marks W f x = some (v x) := by
    intro x
    rw [← mem_held,e]
    unfold u
    split <;> exact Iff.rfl
  obtain ⟨g,q,he,_,hg⟩ := p.fit hf univ
  have hv : mix g S i j = v := by
    funext x
    have := hg x (mem_univ _)
    by_cases hx : x ∈ S <;> simpa [mix,u,hx] using this
  have := q.cross S h
  rw [he,hv] at this
  exact this

end FracDenom.Witness
