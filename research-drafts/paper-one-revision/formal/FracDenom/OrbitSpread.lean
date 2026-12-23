/-
An unaffected site or neighbor suffices to carry the choice to a modified family of lists.
-/
import FracDenom.OrbitActive

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}
variable {U : Site p → ListAt p a → Prop} {f : Slot p a ≃ Name p a} {q : Color p}
open Pentagon (exchange)

theorem gap_ne (hp : 0 < p.h) : (p.h:Site p) ≠ 0 := by
  intro he
  have hu := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by have := p.left.room; omega),ZMod.val_zero] at hu
  omega

theorem stay_near (hp : 0 < p.h) (k i : Site p) :
    ∃ j, (j = i ∨ j = i+p.h ∨ i = j+p.h) ∧ j ≠ k ∧ j ≠ k+p.h := by
  have he : (p.h:Site p)+(p.h:Site p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by have := p.left.room; omega),ZMod.val_zero] at hv
    omega
  by_cases hi : i = k
  · subst i
    refine ⟨k-p.h,Or.inr (Or.inr (sub_add_cancel ..).symm),?_⟩
    constructor
    · exact fun e => gap_ne hp (by linear_combination -e)
    exact fun e => he (by linear_combination -e)
  by_cases hj : i = k+p.h
  · subst i
    refine ⟨k+(p.h:Site p)+p.h,Or.inr (Or.inl rfl),?_,?_⟩
    · exact fun e => he (by linear_combination e)
    exact fun e => gap_ne hp (by linear_combination e)
  exact ⟨i,Or.inl rfl,hi,hj⟩

theorem Chosen.spread (hc : Chosen U e q) (v : Test V)
    (hm : ∀ i : Site p, ∃ j, (j = i ∨ j = i+p.h ∨ i = j+p.h) ∧
      ∀ X, U j (patch e j X) ↔ V j (patch f j X)) : Chosen V f q := by
  apply v.force
  intro i y hi
  obtain ⟨j,hj,he⟩ := hm i
  rcases hj with rfl|hj
  · exact (hc _ _).mp ((he _).mpr hi)
  by_contra hn
  obtain ⟨z,hz,hd⟩ := neighbor hn
  have hv := (he (windowAt z)).mp ((hc j z).mpr hz)
  rcases hj with rfl|rfl
  · exact v.blocked (edges _) (patch_disjoint _ (edges _) hd) hi hv
  exact v.blocked (edges _) (patch_disjoint _ (edges _) hd.symm) hv hi

theorem Chosen.stable (hc : Chosen U e q) (v : Test V)
    (hm : ∃ k : Site p, ∀ i, i ≠ k → i ≠ k+p.h → ∀ X, U i X ↔ V i X) : Chosen V e q := by
  obtain ⟨k,hk⟩ := hm
  apply hc.spread v
  intro i
  obtain ⟨j,hj,hv,hu⟩ := stay_near (le_trans (by decide) v.wide) k i
  exact ⟨j,hj,fun _ => hk _ hv hu _⟩

end FracDenom.Orbit
