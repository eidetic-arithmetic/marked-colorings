/-
An unaffected site or neighbor suffices to carry the choice to a modified family of lists.
-/
import FracDenom.ClockActive

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}

theorem gap_ne (hp : 0 < h) : (h:Site h) ≠ 0 := by
  intro he
  have hu := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by unfold period; omega),ZMod.val_zero] at hu
  omega

theorem stay_near (hp : 0 < h) (k i : Site h) :
    ∃ j, (j = i ∨ j = i+h ∨ i = j+h) ∧ j ≠ k ∧ j ≠ k+h := by
  have he : (h:Site h)+(h:Site h) ≠ 0 := by
    rw [← two_mul,twice]; exact neg_ne_zero.mpr (not_zero hp)
  by_cases hi : i = k
  · subst i
    refine ⟨k-h,Or.inr (Or.inr (sub_add_cancel ..).symm),?_⟩
    constructor
    · exact fun e => gap_ne hp (by linear_combination -e)
    exact fun e => he (by linear_combination -e)
  by_cases hj : i = k+h
  · subst i
    refine ⟨k+(h:Site h)+h,Or.inr (Or.inl rfl),?_,?_⟩
    · exact fun e => he (by linear_combination e)
    exact fun e => gap_ne hp (by linear_combination e)
  exact ⟨i,Or.inl rfl,hi,hj⟩

theorem Chosen.spread (hc : Chosen U e q) (v : Test V)
    (hm : ∀ i : Site h, ∃ j, (j = i ∨ j = i+h ∨ i = j+h) ∧
      ∀ X, U j (patch e j X) ↔ V j (patch f j X)) : Chosen V f q := by
  apply v.force
  intro i y hi
  obtain ⟨j,hj,he⟩ := hm i
  rcases hj with rfl|hj
  · exact (hc _ _).mp ((he _).mpr hi)
  by_contra hn
  have hp := v.wide
  obtain ⟨z,hz,hd⟩ := neighbor (by omega : 0 < h-1) hn
  have hv := (he (windowAt z)).mp ((hc j z).mpr hz)
  rcases hj with rfl|rfl
  · exact v.blocked (patch_disjoint (by omega) _ _ hd) hi hv
  exact v.blocked (patch_disjoint (by omega) _ _ hd.symm) hv hi

theorem Chosen.stable (hc : Chosen U e q) (v : Test V)
    (hm : ∃ k : Site h, ∀ i, i ≠ k → i ≠ k+h → ∀ X, U i X ↔ V i X) : Chosen V e q := by
  obtain ⟨k,hk⟩ := hm
  apply hc.spread v
  intro i
  obtain ⟨j,hj,hv,hu⟩ := stay_near (le_trans (by decide) v.wide) k i
  exact ⟨j,hj,fun _ => hk _ hv hu _⟩

end FracDenom.OddPal
