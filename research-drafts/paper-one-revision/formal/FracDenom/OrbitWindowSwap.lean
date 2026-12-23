/-
After a neighboring transposition fixing a letter, every window missing it avoids an old window containing it.
-/
import FracDenom.OrbitComplement

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {i j k : Color p}
open Rings (arc mem_arc)

theorem crossing (ha : j ∈ arc p.m i) (hb : j+1 ∉ arc p.m i) :
    j+1 = i+p.m := by
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp ha
  have hs : t+1 = p.m := by
    by_contra hn
    exact hb (mem_arc.mpr ⟨t+1,by omega,by rw [Nat.cast_succ,add_assoc]⟩)
  rw [add_assoc,← Nat.cast_succ,show t.succ = p.m from hs]

theorem entering (ha : j ∉ arc p.m i) (hb : j+1 ∈ arc p.m i) : j = i-1 := by
  obtain ⟨t,ht,hv⟩ := mem_arc.mp hb
  cases t with
  | zero => simpa [eq_sub_iff_add_eq] using hv.symm
  | succ t =>
    rw [Nat.cast_succ,← add_assoc] at hv
    exact (ha (mem_arc.mpr ⟨t,by omega,add_right_cancel hv⟩)).elim

theorem swap_window (hi : j ∉ arc p.m i) (hk : k ≠ j) (hk' : k+1 ≠ j) :
    ∃ y, j ∈ arc p.m y ∧ ∀ w ∈ arc p.m i, Equiv.swap k (k+1) w ∉ arc p.m y := by
  by_cases hu : k ∈ arc p.m i ↔ k+1 ∈ arc p.m i
  · obtain ⟨y,hy,hd⟩ := neighbor hi
    refine ⟨y,hy,fun w hw => Finset.disjoint_left.mp hd ?_⟩
    rw [Equiv.swap_apply_def]
    split_ifs with e f
    · exact hu.mp (e ▸ hw)
    · exact hu.mpr (f ▸ hw)
    exact hw
  by_cases hv : k ∈ arc p.m i
  · have hn : k+1 ∉ arc p.m i := fun hf => hu (iff_of_true hv hf)
    obtain ⟨y,hy,hd⟩ := avoid_end hi hk'.symm (Or.inr (crossing hv hn))
    refine ⟨y,hy,fun w hw => Finset.disjoint_left.mp hd ?_⟩
    rw [Equiv.swap_apply_def,mem_insert]
    split_ifs with e f
    · exact Or.inl rfl
    · exact Or.inr hv
    exact Or.inr hw
  have hn : k+1 ∈ arc p.m i := by_contra fun hf => hu (iff_of_false hv hf)
  obtain ⟨y,hy,hd⟩ := avoid_end hi hk.symm (Or.inl (entering hv hn))
  refine ⟨y,hy,fun w hw => Finset.disjoint_left.mp hd ?_⟩
  rw [Equiv.swap_apply_def,mem_insert]
  split_ifs with e f
  · exact Or.inr hn
  · exact Or.inl rfl
  exact Or.inr hw

end FracDenom.Orbit
