/-
Every fresh letter costs at least the weight of the position it replaces.
-/
import FracDenom.WholeColumn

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
variable (p : Color I t κ m L) (q : Packing κ m g v) (h : Fresh v d) (l : κ d = g u)
include p q h l

theorem extra_grid (f : Frame U I) (o : I) :
    Median.Grid t (swap_in L v f u d o) := by
  have z := grid p q f u
  have e {i j : I} (n : i ≠ j) (r : I) :
      Disjoint (feed L v f u d i) (line L v f u r j) :=
    p.apart (changed q h l f i) (q.panel _) (off_mixed q h f u r n)
  constructor
  · intro i j
    by_cases w : o = i
    · simpa [swap_in,w,feed] using p.lists (changed q h l f j)
    simpa [swap_in,w] using z.size i j
  intro i j r s n m
  by_cases w : o = i
  · subst o
    simpa [swap_in,n] using e m j
  by_cases b : o = j
  · simpa [swap_in,w,b,n.symm] using (e m.symm i).symm
  simpa [swap_in,w,b] using z.apart n m

theorem charge (f : Frame U I) :
    one (cube L v) u f ≤ (echoes (feed L v f u d)).card := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by have := p.size; omega : 0 < Fintype.card I)
  have s := agreement p.size p.names (grid p q f u) (extra_grid p q h l f o)
    (o:=o) fun i w => by simp [swap_in,w]
  change axis (line L v f u) ≤ _
  rw [s]
  simpa [swap_in] using TwoBlock.axis_low (swap_in L v f u d o) o

omit p q h l [Fintype U] in
theorem again {A : I → Finset Ω} (a : a' ∈ echoes A) (j : I) :
    ∃ i, i ≠ j ∧ a' ∈ A i := by
  obtain ⟨u,w,n,b,e⟩ := echo_mem.mp a
  by_cases m : u = j
  · subst u; exact ⟨w,n.symm,e⟩
  exact ⟨u,m,b⟩

theorem separate (h' : Fresh v d') (l' : κ d' = g w) (n : d ≠ d') (f : Frame U I) :
    Disjoint (echoes (feed L v f u d)) (echoes (feed L v f w d')) := by
  apply disjoint_left.mpr
  intro a b c
  obtain ⟨j,_,_,e,_⟩ := echo_mem.mp c
  obtain ⟨i,s,y⟩ := again b j
  exact disjoint_left.mp (p.apart (changed q h l f i) (changed q h' l' f j)
    (distinct q h h' n f u w s)) y e

theorem no_row (a : a' ∈ echoes (feed L v f u d)) (j : I) : a' ∉ L (rows v f j) := by
  obtain ⟨i,s,y⟩ := again a j
  exact disjoint_left.mp (p.apart (changed q h l f i) ((q.board f).panel j)
    (off_row q h f u s)) y

end FracDenom.Whole
