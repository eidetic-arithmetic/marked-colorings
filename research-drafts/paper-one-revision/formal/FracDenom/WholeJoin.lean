/-
Splice two panels by taking a single alphabet from the first.
-/
import FracDenom.WholeThree

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable {A B A' B' : Finset X} {l : K}

noncomputable def splice (κ : X → K) (k : K) (A B : Finset X) :=
  (A.filter fun u => κ u = k) ∪ (B.filter fun u => κ u ≠ k)

theorem splice_mem {z : X} :
    z ∈ splice κ k A B ↔ (z ∈ A ∧ κ z = k) ∨ (z ∈ B ∧ κ z ≠ k) := by
  simp only [splice,mem_union,mem_filter]

theorem splice_panel (a : Panel κ m A) (b : Panel κ m B) (k : K) :
    Panel κ m (splice κ k A B) := by
  intro l
  by_cases n : l = k
  · rw [← a l,Panels.count,Panels.count]
    congr 1
    ext z
    simp only [mem_filter,splice_mem]
    grind
  rw [← b l,Panels.count,Panels.count]
  congr 1
  ext z
  simp only [mem_filter,splice_mem]
  grind

theorem splice_apart (a : Disjoint A A') (b : Disjoint B B') (κ : X → K) (k : K) :
    Disjoint (splice κ k A B) (splice κ k A' B') := by
  apply disjoint_left.mpr
  intro z h r
  rw [splice_mem] at h r
  have : z ∈ A → z ∈ A' → False := fun h => disjoint_left.mp a h
  have : z ∈ B → z ∈ B' → False := fun h => disjoint_left.mp b h
  grind

variable [Fintype U]

theorem Packing.splice_input (q : Packing κ m g v) (k : K) (d e : U → I) :
    splice κ k (input v d) (input v e) = input v (fun x => if g x = k then d x else e x) := by
  ext z
  simp only [splice_mem,mem_input]
  constructor
  · rintro (⟨⟨u,rfl⟩,h⟩|⟨⟨u,rfl⟩,h⟩)
    · rw [q.key] at h
      exact ⟨u,by simp [h]⟩
    rw [q.key] at h
    exact ⟨u,by simp [h]⟩
  rintro ⟨u,rfl⟩
  rw [q.key]
  by_cases h : g u = k
  · exact .inl ⟨⟨u,by simp [h]⟩,h⟩
  exact .inr ⟨⟨u,by simp [h]⟩,h⟩

theorem Packing.splice_mix (q : Packing κ m g v) (l : g x = k) (n : g a ≠ k)
    (f : Frame U I) (i j : I) :
    splice κ k (input v (Witness.mix f {x} i j)) (input v (Witness.mix f {a} i j)) =
      input v (Witness.mix f {x,a} i j) := by
  rw [q.splice_input]
  congr 1
  funext w
  simp only [Witness.mix,mem_singleton,mem_insert]
  grind

end FracDenom.Whole
