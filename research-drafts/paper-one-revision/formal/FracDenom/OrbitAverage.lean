/-
Compare the windings of the long and short motions by summing one change at a time over all namings.
-/
import FracDenom.OrbitTest

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}

noncomputable def brief (V : Site p → ListAt p a → Prop) (e : Slot p a ≃ Name p a)
    (r z : ℕ) := follow V (fun i => patch e i (windowAt (pivot p (r+z) i)))

theorem average (hp : 2 ≤ p.h) (V : Site p → ListAt p a → Prop) (r n : ℕ) :
    ∑ σ : Equiv.Perm (Name p a), wind (read ∘ long V σ r) n =
      ∑ e : Slot p a ≃ Name p a, wind (read ∘ brief V e r) n := by
  classical
  unfold wind
  rw [sum_comm,sum_comm (s := (univ : Finset (Slot p a ≃ Name p a)))]
  apply sum_congr rfl
  intro j _
  refine Fintype.sum_equiv
    (Equiv.equivCongr (place p a (r+j)).symm (Equiv.refl (Name p a))) _ _ ?_
  intro σ
  dsimp only [Function.comp_apply,long,brief]
  rw [← add_assoc,couple hp]
  rfl

theorem repeat_wind {f : ℕ → Site p} (v : Function.Periodic f n) (k : ℕ) :
    wind f (k*n) = k*wind f n := by
  induction k with
  | zero => simp [wind]
  | succ k ih =>
    have hh (j : ℕ) : f (k*n+j) = f j := by
      rw [add_comm]; exact v.nat_mul k j
    unfold wind at *
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp_rw [add_assoc (k*n),hh]

theorem Test.periodic (v : Test V) (σ : Equiv.Perm (Name p a)) (r : ℕ) :
    Function.Periodic (read ∘ long V σ r) (p.q*size p a) :=
  fun z => congrArg read (long_closed v.wide V σ r z)

theorem Test.loop (_v : Test V) (e : Slot p a ≃ Name p a) (r : ℕ) :
    Function.Periodic (read ∘ brief V e r) (p.q*p.n) := by
  intro z
  dsimp only [Function.comp_apply,brief]
  rw [← add_assoc]
  simp_rw [closed]

theorem Test.shorten (v : Test V) (hw : wind (read ∘ long V 1 r) (p.q*size p a) ≠ 0) :
    ∃ e : Slot p a ≃ Name p a, wind (read ∘ brief V e r) (p.q*p.n) ≠ 0 := by
  cases a with
  | zero =>
    refine ⟨place p 0 0,?_⟩
    have he : long V 1 r = brief V (place p 0 0) r := by
      funext z
      dsimp only [long,brief]
      unfold panel
      rw [base_alignment p (r+z)]
      rfl
    rwa [he,show size p 0 = p.n by simp [size]] at hw
  | succ a =>
    classical
    by_contra! hn
    let n := p.n*(p.q*size p (a+1))
    have hu : wind (read ∘ long V 1 r) n ≠ 0 := by
      rw [repeat_wind (v.periodic 1 r)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _)) hw
    have eq (σ : Equiv.Perm (Name p (a+1))) :
        wind (read ∘ long V σ r) n = wind (read ∘ long V 1 r) n := by
      rw [repeat_wind (v.periodic σ r),repeat_wind (v.periodic 1 r),v.permute (by omega) σ 1]
    have hz (e : Slot p (a+1) ≃ Name p (a+1)) : wind (read ∘ brief V e r) n = 0 := by
      rw [show n = size p (a+1)*(p.q*p.n) by unfold n; ring,
        repeat_wind (v.loop e r),hn,mul_zero]
    have he := average v.wide V r n
    simp_rw [hz,eq] at he
    rw [sum_const,card_univ,nsmul_eq_mul,sum_const_zero] at he
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hu he

end FracDenom.Orbit
