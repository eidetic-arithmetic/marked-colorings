/-
Each free name used in a column lights at most two rows in that column.
-/
import FracDenom.MajorityColumns

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable {σ : Equiv.Perm I} {i j k l : I}

noncomputable def light (M : Finset Ω) (F : Ω → I → I → I → Prop) (σ : Equiv.Perm I)
    (i k : I) := (extra M F σ k).filter fun a => F a i (σ i) k

theorem lit (p : freeFamily M F) (a : Ω) (ha : a ∈ M) (σ : Equiv.Perm I) (k : I) :
    (univ.filter fun i => F a i (σ i) k).card ≤ 2 := by
  obtain ⟨u,v,w,h,hk⟩ := (p a ha).third k
  have hs : (univ.filter fun i => F a i (σ i) k) ⊆ {u,σ.symm v} := by
    intro i hi
    rcases (p a ha).meet (mem_filter.mp hi).2 h with e|e|e
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (σ.eq_symm_apply.mpr e)))
    exact (hk e).elim
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

theorem double_light (p : freeFamily M F) (σ : Equiv.Perm I) (k : I) :
    ∑ i, (light M F σ i k).card ≤ 2 * (extra M F σ k).card := by
  have hg := sum_le_sum (s := extra M F σ k)
    (fun a ha => lit p a (mem_sdiff.mp (mem_filter.mp ha).1).1 σ k)
  simp only [card_filter,sum_const,smul_eq_mul] at hg
  simp only [light,card_filter]
  rw [sum_comm,mul_comm]
  exact hg

theorem cover_light (p : freeFamily M F) (σ : Equiv.Perm I) (i k : I) :
    hit M F i (σ i) k ⊆ stock M F i (σ i) ∪ light M F σ i k := by
  intro a ha
  obtain ⟨hm,h⟩ := hit_mem.mp ha
  by_cases he : a ∈ used M F σ
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    have hg := (p _ hm).cross (stock_mem.mp hj).2 h
    obtain rfl := hg.elim id (fun e => σ.injective e)
    exact mem_union_left _ hj
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hm,he⟩,i,h⟩,h⟩)

end FracDenom.Majority
