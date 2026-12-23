/-
Both witness types give the same loss condition on two marks.
-/
import FracDenom.MergerOutside

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


omit [Fintype X] [Fintype I] [Fintype Ω] in
theorem count_pair (h : M.src = {u,v}) (d : u ≠ v) (f : Frame X I) (i : I) :
    occurrences M f i =
      (if place M f u = i then 1 else 0) + (if place M f v = i then 1 else 0) := by
  have hu : u ∈ M.src := h.symm ▸ mem_insert_self ..
  rw [occ_erase hu,h,erase_insert (by simp [d]),add_comm]
  by_cases e : place M f v = i <;> simp [filter_singleton,e]

theorem Profile.match_iff (p : Profile F x M) (h : M.src = {u,v}) (d : u ≠ v)
    (f : Frame X I) : Loss F x f ↔ place M f u = place M f v := by
  rcases p with ⟨a,_⟩|⟨_,a|a⟩
  · simp [h] at a
  · rw [a f]
    constructor
    · rintro ⟨r,hr⟩
      exact (hr u (by simp [h])).trans (hr v (by simp [h])).symm
    intro he
    refine ⟨place M f v,?_⟩
    intro y hy
    rw [h] at hy
    rcases mem_insert.mp hy with rfl|hy
    · exact he
    rw [mem_singleton.mp hy]
  rw [a.2 f]
  constructor
  · intro e
    by_contra hn
    have := e (place M f u)
    simp [count_pair h d,h,d,Ne.symm hn] at this
  intro e i
  rw [count_pair h d,e,h]
  split <;> simp [d]

end FracDenom.Merger
