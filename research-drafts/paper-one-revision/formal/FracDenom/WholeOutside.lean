/-
All other chosen letters are unchanged when two positions are reordered.
-/
import FracDenom.WholeCube

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}

omit [Fintype I] [Fintype Ω] in
theorem Packing.rest_mem (q : Packing κ m g v) {z : X} :
    z ∈ rest (rows v f) (col v f x) (col v f y) i ↔
      ∃ u, u ≠ x ∧ u ≠ y ∧ col v f u i = z := by
  rw [rest,mem_sdiff,mem_rows]
  constructor
  · rintro ⟨⟨u,rfl⟩,k⟩
    exact ⟨u,fun e => k (by rw [e]; simp),fun e => k (by rw [e]; simp),rfl⟩
  rintro ⟨u,d,n,rfl⟩
  refine ⟨⟨_,rfl⟩,fun k => ?_⟩
  rw [mem_insert,mem_singleton] at k
  exact k.elim (fun e => d (q.inj_col e).1) (fun e => n (q.inj_col e).1)

omit [Fintype I] [Fintype Ω] in
theorem Packing.fix (q : Packing κ m g v) (h : ∀ u, u ≠ x → u ≠ y → f' u = f u) :
    rest (rows v f') (col v f' x) (col v f' y) =
    rest (rows v f) (col v f x) (col v f y) := by
  funext i
  ext z
  rw [q.rest_mem,q.rest_mem]
  refine exists_congr fun u => and_congr_right fun d => and_congr_right fun n => ?_
  rw [col,col,h u d n]

omit [Fintype U] [Fintype I] [Fintype Ω] in
theorem reorder (v : U → I → X) (f f' : Frame U I) (x : U) :
    ∃ σ : Equiv.Perm I, col v f' x = col v f x ∘ σ :=
  ⟨(f' x).trans (f x).symm,by funext i; simp [col]⟩

theorem persist (p : Color I t κ m L) (q : Packing κ m g v) (h : g x = g y)
    (n : x ≠ y) (w : ∀ u, u ≠ x → u ≠ y → f' u = f u) :
    max (Merger.one (cube L v) x f) (Merger.one (cube L v) y f) =
      max (Merger.one (cube L v) x f') (Merger.one (cube L v) y f') ∧
    (Merger.one (cube L v) x f < Merger.one (cube L v) y f →
      Merger.one (cube L v) y f' = Merger.one (cube L v) y f) := by
  obtain ⟨σ,a⟩ := reorder v f f' x
  obtain ⟨τ,b⟩ := reorder v f f' y
  have l := q.at_key f' h
  have r := q.path f' y
  have e := q.fix w
  rw [a] at l e
  rw [b] at r e
  simp only [q.one,a,b]
  exact Panels.persist p (q.board f) (q.at_key f h) (q.path f y) (q.apart f n) l r e

end FracDenom.Whole
