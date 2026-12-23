/-
Unused letters can be independently arranged, keeping the labels of all cuts fixed.
-/
import FracDenom.WitnessMarks

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


variable {u v : X → I}

theorem Low.fit (p : Low L W m f)
    (matchAt : ∀ x, tag W f {x} = some (u x) ↔ marks W f x = some (v x))
    (S : Finset X) :
    ∃ g, Low L W m g ∧ tag W g = tag W f ∧ marks W g = marks W f ∧
      ∀ x ∈ S, g x (u x) = v x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,p,rfl,rfl,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨g,q,e,k,h⟩ := ih
    let i := u x
    let j := (g x).symm (v x)
    have he : tag W g {x} = some i ↔ tag W g {x} = some j := by
      rw [← marked W g x (v x),k,e]
      exact matchAt x
    by_cases hn : i = j
    · refine ⟨g,q,e,k,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact (congrArg (g _) hn).trans (Equiv.apply_symm_apply _ _)
      exact h _ hy
    have ht : ¬Hit (tag W g {x}) i j := by
      intro ha
      have hi := ha.elim id he.mpr
      exact hn (Option.some.inj (hi.symm.trans (he.mp hi)))
    have q' := q.fixed hn ht
    refine ⟨_,q',(q.one q').trans e,(q.stamp q').trans k,?_⟩
    intro y hyt
    rcases mem_insert.mp hyt with rfl|hy
    · change flip g {_} i j _ i = _
      simp [flip,turn_apply,j]
    have hyx : y ≠ x := by rintro rfl; exact hx hy
    simpa [flip,turn_apply,hyx] using h y hy

end FracDenom.Witness
