/-
The column count is exactly one when the marks are separated, and otherwise zero.
-/
import FracDenom.ControllerOccupied

open Finset
namespace FracDenom.Controller

open Witness Merger Majority
open scoped Classical
variable {X I : Type} [Fintype I]
variable {M : Marks X I} {U : Finset X}
variable {x y : X} {v w : X → I} {i j k : I} {f : Frame X I}

variable (r : Design U x M)


theorem Design.read (f : Frame X I) (i : I) :
    echoes (fun j => r.lists (mix f {x} i j)) =
      if SameRow M f then ∅ else {Sum.inr (f x i)} := by
  ext z
  rw [echo_mem]
  constructor
  · rintro ⟨j,k,e,hj,hk⟩
    cases z with
    | inl a =>
      exact (disjoint_left.mp (r.base_disjoint (r.different f i e))
        (inl_mem_disjSum.mp hj) (inl_mem_disjSum.mp hk)).elim
    | inr a =>
      have h (s : I) (ha : Sum.inr a ∈ r.lists (mix f {x} i s)) :
          (present M (mix f {x} i s)).Nonempty := by
        by_contra n
        have he := inr_mem_disjSum.mp ha
        simp only [supply_empty (not_nonempty_iff_eq_empty.mp n),notMem_empty] at he
      have u := h j hj
      have v := h k hk
      have he := inr_mem_disjSum.mp hj
      rw [r.request _ u v e] at he
      rw [ite_eq_right (r.varied i e u v),mem_singleton,mem_singleton.mp he]
  intro a
  split at a
  next => exact (notMem_empty _ a).elim
  next h =>
    obtain rfl := mem_singleton.mp a
    obtain ⟨j,k,e,u,v⟩ := r.any h i
    refine ⟨j,k,e,inr_mem_disjSum.mpr ?_,inr_mem_disjSum.mpr ?_⟩
    · rw [r.request _ u v e]
      exact mem_singleton_self _
    rw [r.request _ v u e.symm]
    exact mem_singleton_self _

theorem Design.amount (f : Frame X I) :
    one r.lists x f = if SameRow M f then 0 else 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by have := r.rate; omega)
  unfold one face axis
  obtain ⟨j,hj⟩ := Nat.sInf_mem (show (Set.range (fun i =>
    (echoes fun j => r.lists (mix f {x} i j)).card)).Nonempty from ⟨_,i,rfl⟩)
  dsimp only at hj
  rw [← hj,r.read]
  split <;> simp

end FracDenom.Controller
