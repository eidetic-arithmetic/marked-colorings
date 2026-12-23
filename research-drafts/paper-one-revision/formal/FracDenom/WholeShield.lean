/-
An occurrence on a fresh column must meet the pair selected at its row.
-/
import FracDenom.WholeBudget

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
open Merger
open Majority
variable {G H : I → I → Finset Ω} {d d' : X} {a' : Ω}
open TwoBlock EdgeGrid
variable {e : Finset (PairIndex I)}

omit [Fintype I] in
theorem Fresh.pair (a : Fresh v d) (f : Frame U I) (x y : U) (i : I) (e : Finset (PairIndex I)) :
    d ∉ pairInput v f x y i e := by
  intro h
  rcases mem_union.mp h with q|q
  · exact a.row f i ((mem_sdiff.mp q).1)
  obtain ⟨s,_,g⟩ := mem_image.mp q
  cases s with
  | inl j => exact a x (f x j) g
  | inr j => exact a y (f y j) g

omit [Fintype I] in
theorem selected (q : Packing κ m g v) (h : g x = g y) (n : x ≠ y) (f : Frame U I)
    (σ : Equiv.Perm I) (i : I) :
    rows v (turn f {x} σ) i = pairInput v f x y i (TwoBlock.diag (left I ∘ σ) (right I) i) := by
  have k : Witness.row (turn f {x} σ) i = Witness.mix f {x} (σ i) i :=
    funext (turn_apply f {x} σ i)
  rw [rows,k]
  simpa [TwoBlock.diag,pairInput,Panels.place] using (select_left q h n f (σ i) i).symm

theorem protects (p : Color I t κ m L) (q : Packing κ m g v)
    (h : g x = g y) (n : x ≠ y) (a : Fresh v d) (l : κ d = g u)
    (w : a' ∈ feed L v (turn f {x} σ) u d i) :
    Shield (pairArray L (rows v f) (col v f x) (col v f y))
      (TwoBlock.diag (left I ∘ σ) (right I)) a' i := by
  intro r e s c b
  apply meet_iff.mpr
  intro z
  have m := pair_apart q h n f s z
  rw [← selected q h n] at m
  have v' := Disjoint.mono_right (change_sub v (turn f {x} σ) u d i)
    (disjoint_insert_right.mpr ⟨a.pair f x y r e,m⟩)
  exact disjoint_left.mp (p.apart (legal q h n f r c) (changed q a l _ _) v') b w

end FracDenom.Whole
