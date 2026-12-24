/-
One extra name per split and per single step, with the exact new overlap.
-/
import FracDenom.HalfMoveKept
import FracDenom.HalfMoveBonus

open Finset SimpleGraph
namespace FracDenom.HalfMove

open scoped Classical
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n z j k m : ℕ}

variable [DecidableEq Ω] {f : Fold G Ω s} {T E H : Finset Ω}


lemma combined {U W : Type} {A B : Finset U} {C D : Finset W} (p : Disjoint A B)
    (q : Disjoint C D) : Disjoint (A.disjSum C) (B.disjSum D) := by
  refine Finset.disjoint_left.mpr ?_
  rintro (o|o) i j
  · exact Finset.disjoint_left.mp p (inl_mem_disjSum.mp i) (inl_mem_disjSum.mp j)
  exact Finset.disjoint_left.mp q (inr_mem_disjSum.mp i) (inr_mem_disjSum.mp j)

lemma sizes (v : Data f a b T E H m) (i : V) :
    #(kept f a b T E H i) + (#(bonus f a b T i) + #(single a m i)) = s := by
  by_cases u : i = a
  · subst i
    have e : Disjoint (f.colors a \ E) T := v.outside.1.symm.mono_left sdiff_subset
    have h := card_le_card (v.left.trans inter_subset_left)
    rw [f.size] at h
    simp [kept,v.distinct,bonus,single,card_union_of_disjoint e,
      card_sdiff_of_subset (v.left.trans inter_subset_left),f.size,v.first]
    have := v.first
    omega
  by_cases z : i = b
  · subst i
    have h := card_le_card (v.right.trans inter_subset_right)
    rw [f.size] at h
    simp [kept,u,bonus,single,card_sdiff_of_subset (v.right.trans inter_subset_right),f.size]
    have := v.second
    omega
  by_cases h : G.Adj a i
  · simp [kept,u,z,h,bonus,single,card_subtype]
    rw [show (f.colors i).filter (· ∈ T) = f.colors i ∩ T by ext; simp,
      card_sdiff_add_card_inter,f.size]
  simp [kept,u,z,h,bonus,single,f.size]

noncomputable def moved (v : Data f a b T E H m) : Fold G (Ω ⊕ T ⊕ Fin m) s where
  colors i := (kept f a b T E H i).disjSum ((bonus f a b T i).disjSum (single a m i))
  size i := by rw [card_disjSum,card_disjSum,sizes v]
  separate _ _ h := combined (kept_sep v h) (combined (bonus_sep v.outside h) (single_sep h))

theorem overlap (v : Data f a b T E H m) :
    (moved v).joint a b = f.joint a b - (2*#T+m) := by
  have h : (moved v).colors a ∩ (moved v).colors b =
      (kept f a b T E H a ∩ kept f a b T E H b).disjSum ∅ := by
    ext (i|i|i) <;> simp [moved,bonus,single,v.distinct,v.distinct.symm]
  rw [Fold.joint,h,card_disjSum,card_empty,add_zero,spent v]

end FracDenom.HalfMove
