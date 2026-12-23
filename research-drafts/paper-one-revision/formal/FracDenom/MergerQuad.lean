/-
Four distinct positions in an order chosen for the two sections.
-/
import FracDenom.MergerFive

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type}
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I}
variable {w a b : X}


structure Quad (U : Finset X) (x y u v : X) : Prop where
  list : U = {x,y,u,v}
  xy : x ≠ y
  xu : x ≠ u
  xv : x ≠ v
  yu : y ≠ u
  yv : y ≠ v
  uv : u ≠ v

variable (r : Quad U x y u v)
include r

theorem Quad.mx : x ∈ U := by simp [r.list]

theorem Quad.my : y ∈ U := by simp [r.list]

theorem Quad.mu : u ∈ U := by simp [r.list]

theorem Quad.mv : v ∈ U := by simp [r.list]

theorem Quad.flip : Quad U y x u v := by
  refine ⟨?_,r.xy.symm,r.yu,r.yv,r.xu,r.xv,r.uv⟩
  rw [r.list,insert_comm x y]

theorem Quad.swap : Quad U x y v u := by
  refine ⟨?_,r.xy,r.xv,r.xu,r.yv,r.yu,r.uv.symm⟩
  rw [r.list,pair_comm u v]

theorem Quad.rotate : Quad U y u x v := by
  refine ⟨?_,r.yu,r.xy.symm,r.yv,r.xu.symm,r.uv,r.xv⟩
  rw [r.list,insert_comm x y,insert_comm x u]

theorem Quad.rest : others U x y = {u,v} := by
  ext z
  simp only [mem_others,r.list,mem_insert,mem_singleton]
  have := r.xu
  have := r.xv
  have := r.yu
  have := r.yv
  grind

theorem Quad.erase : U.erase x = {y,u,v} := by
  rw [whole_erase r.my r.xy,r.rest]

theorem Quad.complement : Disjoint ({x,v} : Finset X) {y,u} ∧ ({x,v} : Finset X) ∪ {y,u} = U := by
  constructor
  · simp [r.xy.symm,r.xu.symm,r.yv,r.uv]
  ext z
  simp only [r.list,mem_union,mem_insert,mem_singleton]
  grind

end FracDenom.Merger
