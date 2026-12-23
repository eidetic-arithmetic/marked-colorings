/-
Each cross pair selects the corresponding singleton face in the original cube.
-/
import FracDenom.WholeJoin

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
open TwoBlock
variable (q : Packing κ m g v) (h : g x = g y) (d : x ≠ y)
include q h d

noncomputable def pairInput (v : U → I → X) (f : Frame U I) (x y : U) :=
  Panels.place (rest (rows v f) (col v f x) (col v f y))
    (letters (col v f x) (col v f y))

theorem legal (f : Frame U I) (i : I) {e : Finset (PairIndex I)} (l : e.card = 2) :
    Panel κ m (pairInput v f x y i e) :=
  ((q.board f).slot (q.at_key f h) (q.path f y) (q.apart f d)).panel _ _ l

theorem pair_apart (f : Frame U I) {e e' : Finset (PairIndex I)} (n : i ≠ j)
    (u : Disjoint e e') : Disjoint (pairInput v f x y i e) (pairInput v f x y j e') :=
  ((q.board f).slot (q.at_key f h) (q.path f y) (q.apart f d)).disjoint n u

theorem select_left (f : Frame U I) (i j : I) :
    pairInput v f x y j {left I i,right I j} = input v (Witness.mix f {x} i j) := by
  have u := q.at_key f h
  have a := q.path f y
  have b := ((q.board f).slot u a (q.apart f d)).replaceAt_eq (split I) i j
  rw [read_left,read_right,fill_restore u a] at b
  rw [q.replace]
  simpa [pairInput,Panels.place] using b.symm

theorem select_right (f : Frame U I) (i j : I) :
    pairInput v f x y j {right I i,left I j} = input v (Witness.mix f {y} i j) := by
  have u := q.at_key f h
  have a := q.path f y
  have b := ((q.board f).slot u a (q.apart f d)).replaceAt_eq (split I).symm i j
  rw [read_left,read_right,fill_swap,fill_restore u a] at b
  rw [q.replace]
  simpa [pairInput,Panels.place] using b.symm

end FracDenom.Whole
