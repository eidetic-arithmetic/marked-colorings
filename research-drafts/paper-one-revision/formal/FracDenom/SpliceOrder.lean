/-
Above two the order on graph prices has a cover inside
every strict interval. Every such step is a finite change.
-/
import FracDenom.SplicePrefix

open SimpleGraph
namespace FracDenom.Splice
open Swing

variable {f h u v : ℕ → ℕ}

structure Covers (f h : ℕ → ℕ) : Prop where
  low : Price f
  high : Price h
  strict : f < h
  gap : ∀ u, Price u → f ≤ u → u ≤ h → u = f ∨ u = h

theorem witness (he : f < h) : ∃ s, f s < h s := by
  by_contra! hn
  exact he.not_ge hn

theorem Covers.finite (w : Covers f h) (hp : 3 ≤ f 1) : FiniteChange f h := by
  obtain ⟨s,hs⟩ := witness w.strict
  obtain ⟨u,t⟩ := splice w.low hp w.high w.strict.le s
  rcases w.gap u t.price t.low t.high with he|he
  · exact (hs.ne ((congrFun he s).symm.trans (t.initial s le_rfl))).elim
  exact he ▸ t.last

theorem FiniteChange.interval (ht : FiniteChange f h) : (Set.Icc f h).Finite := by
  obtain ⟨B,hB⟩ := ht
  let D := (i : Fin B) → Fin (h i.val+1)
  let F (d : D) (s : ℕ) := if hs : s < B then (d ⟨s,hs⟩).val else f s
  refine (Set.finite_range F).subset ?_
  rintro u ⟨hl,hu⟩
  refine ⟨fun i => ⟨u i.val,Nat.lt_succ_of_le (hu _)⟩,funext fun s => ?_⟩
  unfold F
  split
  · rfl
  next hs => exact (hl s).antisymm ((hu s).trans_eq (hB s (Nat.le_of_not_gt hs)))

theorem exists_cover (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h) (he : f < h) :
    ∃ u, Covers f u ∧ u ≤ h := by
  obtain ⟨s,hs⟩ := witness he
  obtain ⟨v,t⟩ := splice hf hp hh he.le s
  have hv : f < v := lt_of_le_of_ne t.low fun e =>
    hs.ne ((congrFun e s).trans (t.initial s le_rfl))
  let A := {u | Price u ∧ f < u ∧ u ≤ v}
  have ha : A.Finite := t.last.interval.subset fun _ hu => ⟨hu.2.1.le,hu.2.2⟩
  obtain ⟨u,⟨hu,hl,hv⟩,hm⟩ := ha.exists_minimal ⟨v,t.price,hv,le_rfl⟩
  refine ⟨u,⟨hf,hu,hl,fun j hj hlo hhi => ?_⟩,hv.trans t.high⟩
  rcases hlo.eq_or_lt with e|e
  · exact Or.inl e.symm
  exact Or.inr (hhi.antisymm (hm ⟨hj,e,hhi.trans hv⟩ hhi))

end FracDenom.Splice
