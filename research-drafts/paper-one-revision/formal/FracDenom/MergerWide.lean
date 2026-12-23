/-
At four positions a rule with no pair support is constant or uses all the other positions.
-/
import FracDenom.MergerThree

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}
variable {D : X → Marks X I} {w a b : X}


omit [Fintype I] [Fintype X] [Fintype Ω] in
theorem quad_of_pair (hc : U.card = 4) (hx : x ∈ U) (hy : y ∈ U) (d : x ≠ y) :
    ∃ u v, Quad U x y u v := by
  have he := (pair_rest hx hy d).2.2
  obtain ⟨u,v,a,h⟩ := card_eq_two.mp (show (others U x y).card = 2 by omega)
  have hu := mem_others.mp (show u ∈ others U x y by simp [h])
  have hv := mem_others.mp (show v ∈ others U x y by simp [h])
  refine ⟨u,v,?_,d,hu.1.symm,hv.1.symm,hu.2.1.symm,hv.2.1.symm,a⟩
  rw [← h,insert_comm,reconstruct hx hy d]

theorem Quad.available (r : Quad U x y u v) (p : System U t F) (q : Book F D)
    (h : (D u).src ≠ {x,y}) (g : (D v).src ≠ {x,y}) : Available F U x y := by
  apply q.free p r.xy
  intro z hz
  rw [r.rest] at hz
  rcases mem_insert.mp hz with rfl|hz
  · exact h
  rw [mem_singleton.mp hz]
  exact g

theorem Profile.subset (q : Profile F x M) (p : System U t F) : M.src ⊆ U.erase x :=
  fun _ hx => mem_erase.mpr (q.inside p hx).symm

theorem Profile.wide (q : Profile F x M) (p : System U t F) (hc : U.card = 4)
    (hx : x ∈ U) (n : M.src.card ≠ 2) :
    Fixed F x ∨ (M.src = U.erase x ∧ (Group F x M ∨ ModTwo F x M)) := by
  rcases q.cases with ⟨_,h⟩|⟨a,_,b⟩
  · exact .inl h
  have he := card_erase_of_mem hx
  exact .inr ⟨eq_of_subset_of_card_le (q.subset p) (by omega),b⟩

theorem Quad.tied (r : Quad U x y u v) (p : System U t F) (q : Profile F x M)
    (hc : U.card = 4) (n : M.src.card ≠ 2) (h : ¬(M.src = U.erase x ∧ ModTwo F x M)) :
    Tied F x M u v := by
  rcases q.wide p hc r.mx n with g|⟨e,g⟩
  · exact .inl g
  exact .inr ⟨by simp [e,r.erase],by simp [e,r.erase],g.resolve_right (fun a => h ⟨e,a⟩)⟩

end FracDenom.Merger
