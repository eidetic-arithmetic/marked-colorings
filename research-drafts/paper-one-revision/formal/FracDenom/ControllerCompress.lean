/-
When one common-row condition holds without the other, the second set of marks can be placed in exactly two rows.
-/
import FracDenom.ControllerRule

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


omit [Fintype X] [Fintype I] in
theorem pick_row (h : ¬ SameRow N f) (i : I) :
    ∃ r, (∃ y ∈ N.src, place N f y = r) ∧ (∃ y ∈ N.src, place N f y ≠ r) ∧
      ∀ y ∈ N.src, place N f y ≠ r → place N f y ≠ i := by
  have diff (r : I) : ∃ y ∈ N.src, place N f y ≠ r := by
    by_contra! e
    exact h ⟨r,e⟩
  by_cases e : ∃ y ∈ N.src, place N f y = i
  · exact ⟨i,e,diff i,fun _ _ a => a⟩
  obtain ⟨y,a,_⟩ := diff i
  exact ⟨place N f y,⟨y,a,rfl⟩,diff _,fun z hz _ eq => e ⟨z,hz,eq⟩⟩

omit [Fintype X] in
theorem pack (hc : 3 ≤ Fintype.card I) (m : SameRow M f) (n : ¬ SameRow N f) :
    ∃ (g : Frame X I) (S : Finset X) (i j : I), S ⊆ N.src ∧ SameRow M g ∧
      ¬ SameRow N g ∧ ∀ σ : Equiv.Perm I, σ i = j → SameRow N (turn g S σ) := by
  obtain ⟨i,hi⟩ := m
  obtain ⟨r,⟨y,hy,ry⟩,⟨z,hz,rz⟩,hr⟩ := pick_row n i
  obtain ⟨s,hs,hs'⟩ := third hc r i
  let S := N.src.filter fun w => place N f w ≠ r
  let g : Frame X I := fun w =>
    if w ∈ S then (Equiv.swap (place N f w) s).trans (f w) else f w
  have mm : SameRow M g := by
    refine ⟨i,fun w hw => ?_⟩
    by_cases a : w ∈ S
    · obtain ⟨b,c⟩ := mem_filter.mp a
      have e : place M g w = Equiv.swap (place N f w) s (place M f w) := by
        simp [place,loc,g,a]
      rw [e,hi w hw,Equiv.swap_apply_of_ne_of_ne (hr w b c).symm hs'.symm]
    simp [place,loc,g,a] at *
    exact hi w hw
  have ng (w : X) (hw : w ∈ N.src) :
      place N g w = if w ∈ S then s else r := by
    by_cases a : w ∈ S
    · simp [place,loc,g,a]
    have e : place N f w = r := by by_contra ne; exact a (mem_filter.mpr ⟨hw,ne⟩)
    simpa [place,loc,g,a] using e
  refine ⟨g,S,r,s,filter_subset _ _,mm,?_,?_⟩
  · rintro ⟨j,hj⟩
    have he := (hj z hz).trans (hj y hy).symm
    rw [ng z hz,ng y hy] at he
    simp [S,hz,rz,ry,hs] at he
  intro σ e
  refine ⟨r,fun w hw => ?_⟩
  rw [place_turn,ng w hw]
  by_cases a : w ∈ S <;> simp [a,Equiv.symm_apply_eq,e]

end FracDenom.Controller
