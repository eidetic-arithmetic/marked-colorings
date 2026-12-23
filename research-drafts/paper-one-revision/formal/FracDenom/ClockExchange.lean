/-
Swaps at the odd-cycle spacing generate all permutations, including when the number of letters is even.
-/
import FracDenom.ClockPanel

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}

open Pentagon (exchange)

theorem step_unit (hp : 0 < h) (a : ℕ) :
    (1-(h:Name h a)*(a+1))*period h = (1:Name h a) := by
  have he : (period h:Name h a) = 2*h+1 := by unfold period; push_cast; rfl
  linear_combination he - (h:Name h a) * mod_letter hp a

theorem generate {P : Equiv.Perm (Name h a) → W}
    (hp : 0 < h) (v : ∀ x, exchange P x (x+(period h:Name h a)))
    (x y : Name h a) : exchange P x y := by
  have reach (k : ℕ) : exchange P x (x+(k:Name h a)*period h) := by
    induction k with
    | zero => simp [Pentagon.exchange.refl]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ih.trans (v _)
  have eq := reach ((y-x)*(1-(h:Name h a)*(a+1))).val
  rwa [ZMod.natCast_zmod_val,mul_assoc,step_unit hp,mul_one,add_sub_cancel] at eq

def Tame (A B : Finset (Site h)) :=
  ∃ j : Site h, ∀ i, i ≠ j → i ≠ j+h → (i ∈ A ↔ i ∈ B)

theorem Tame.close {A B : Finset (Site h)} (e : Tame A B) : Close A B := by
  obtain ⟨j,hj⟩ := e
  refine ⟨{j,j+h},(card_insert_le ..).trans (by simp),?_⟩
  intro i hi
  simp at hi
  exact hj i hi.1 hi.2

theorem same_start (hp : 0 < h) (i : Site h) (d : ℕ) :
    AtMost (last i) (arc (span h d) i) (arc h i) := by
  intro j hj
  unfold span
  split
  · rw [← erase_last hp,mem_erase,and_iff_right hj]
  rfl

theorem next_start (hp : 0 < h) (i : Site h) (d : ℕ) :
    Tame (arc h i) (arc (span h d) (i+1)) := by
  refine ⟨i,?_⟩
  intro j hj hk
  have hv := same_start hp (i+1) d j (by rw [last,show i+1+(h:Site h)-1 = i+h by abel]; exact hk)
  have ht : j ∈ arc h i ↔ j ∈ arc (h-1) (i+1) := by
    rw [← erase_front hp,mem_erase,and_iff_right hj]
  exact ht.trans (by
    rw [hv,← erase_last hp,last,mem_erase,show i+1+(h:Site h)-1=i+h by abel,and_iff_right hk])

theorem large (ha : 0 < a) : period h < size h a := by
  have := Nat.mul_le_mul_left (period h) ha
  rw [Nat.mul_one] at this
  rw [size]
  have : 0 < period (h-1) := by unfold period; omega
  omega

theorem gap (ha : 0 < a) (x : Name h a) (z : ℕ) :
    ((x+(period h:Name h a))-(z:Name h a)).val =
      ((x-(z:Name h a)).val+period h)%size h a := by
  rw [add_sub_right_comm,ZMod.val_add,ZMod.val_natCast_of_lt (large ha)]

end FracDenom.OddPal
