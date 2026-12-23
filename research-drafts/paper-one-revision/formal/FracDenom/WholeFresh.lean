/-
A fresh letter replacing a single block in each of the ordinary rows.
-/
import FracDenom.WholeCeiling

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {d d' : X}

def Fresh (v : U → I → X) (d : X) := ∀ u i, v u i ≠ d

noncomputable def change (v : U → I → X) (f : Frame U I) (u : U) (d : X) (i : I) :=
  insert d ((rows v f i).erase (col v f u i))

theorem change_sub (v : U → I → X) (f : Frame U I) (u : U) (d : X) (i : I) :
    change v f u d i ⊆ insert d (rows v f i) :=
  insert_subset_insert d (erase_subset ..)

theorem Fresh.off (h : Fresh v d) (s : U → I) : d ∉ input v s := by
  intro p
  obtain ⟨u,e⟩ := mem_input.mp p
  exact h _ _ e

theorem Fresh.row (h : Fresh v d) (f : Frame U I) (i : I) : d ∉ rows v f i :=
  h.off _

theorem changed (q : Packing κ m g v) (p : Fresh v d) (e : κ d = g u)
    (f : Frame U I) (i : I) : Panel κ m (change v f u d i) := by
  have a := q.path f u
  have l : {col v f u i} ⊆ rows v f i := singleton_subset_iff.mpr (a.mem i)
  have h := ((q.board f).panel i).exchange l
    (k:=g u) (W:={d}) (by simpa [Uniform] using a.same i) (by simpa [Uniform] using e)
    (by simp) (by
      apply disjoint_singleton_right.mpr
      exact fun h => p.row f i (sdiff_subset h))
  simpa [change,sdiff_singleton_eq_erase,union_comm] using h

theorem distinct (q : Packing κ m g v) (p : Fresh v d) (p' : Fresh v d') (n : d ≠ d')
    (f : Frame U I) (u w : U) (l : i ≠ j) :
    Disjoint (change v f u d i) (change v f w d' j) := by
  refine Disjoint.mono (change_sub ..) (change_sub ..) ?_
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [n,p.row],p'.row f i,(q.board f).apart l⟩

theorem off_row (q : Packing κ m g v) (p : Fresh v d) (f : Frame U I) (u : U)
    (l : i ≠ j) : Disjoint (change v f u d i) (rows v f j) :=
  Disjoint.mono_left (change_sub ..)
    (disjoint_insert_left.mpr ⟨p.row f j,(q.board f).apart l⟩)

theorem off_mixed (q : Packing κ m g v) (p : Fresh v d) (f : Frame U I) (u : U)
    (r : I) (l : i ≠ j) :
    Disjoint (change v f u d i) (input v (Witness.mix f {u} r j)) := by
  rw [change,disjoint_insert_left]
  refine ⟨p.off _,disjoint_left.mpr ?_⟩
  intro z a b
  obtain ⟨e,h⟩ := mem_erase.mp a
  obtain ⟨w,rfl⟩ := mem_rows.mp h
  rcases (mixed ..).mp b with ⟨x,h,g⟩|⟨x,_,g⟩
  · have y := (q.inj_col g).1
    exact e (by rw [← y,mem_singleton.mp h])
  exact l (q.inj_col g).2.symm

end FracDenom.Whole
