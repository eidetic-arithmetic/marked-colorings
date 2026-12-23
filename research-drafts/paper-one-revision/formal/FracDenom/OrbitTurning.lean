/-
Neighbors in the circular factor. A prescribed value can avoid a specified change time.
-/
import FracDenom.OrbitRule

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}


theorem next_wait (z : ℕ) (i : Site p) :
    timing z (i+(p.h:Site p)) = timing z i - 1 := by
  unfold timing phase
  rw [Nat.cast_one,mul_one]
  linear_combination -p.mod_q

theorem next_value {x : Color p} (hz : (z:Color p) ≠ p.q*x)
    (hi : pivot p z i = x) : pivot p z (i+(p.h:Site p)) = x+p.m := by
  have hv := pivot_eq z i
  rw [hi] at hv
  have ht := ZMod.val_lt (timing z i)
  have h₀ : 1 ≤ (timing z i).val := by
    by_contra! hu
    exact hz (by simpa [show (timing z i).val = 0 by omega] using hv.symm)
  have he : timing z (i+(p.h:Site p)) = ↑((timing z i).val-1) := by
    rw [next_wait,Nat.cast_sub h₀,ZMod.natCast_zmod_val,Nat.cast_one]
  apply p.sec
  dsimp only
  rw [pivot_eq,he,ZMod.val_natCast_of_lt (by omega),Nat.cast_sub h₀,Nat.cast_one,
    mul_add,p.mod_n,hv]; abel

theorem prior_value {x : Color p} (hz : (z:Color p) ≠ p.q*x-↑(p.q-1))
    (hi : pivot p z i = x) : pivot p z (i-(p.h:Site p)) = x-p.m := by
  have hv := pivot_eq z i
  rw [hi] at hv
  have ht := ZMod.val_lt (timing z i)
  have h₀ : (timing z i).val+1 < p.q := by
    by_contra! hu
    apply hz
    rw [hv,show (timing z i).val = p.q-1 by omega,add_sub_cancel_right]
  have he : timing z (i-(p.h:Site p)) = ↑((timing z i).val+1) := by
    have hh := next_wait z (i-(p.h:Site p))
    rw [sub_add_cancel] at hh
    rw [Nat.cast_succ,ZMod.natCast_zmod_val,hh,sub_add_cancel]
  apply p.sec
  dsimp only
  rw [pivot_eq,he,ZMod.val_natCast_of_lt h₀,Nat.cast_succ,mul_sub,p.mod_n,hv]; abel

theorem away (x y : Color p) : ∃ z : ℕ, (z:Color p) ≠ x ∧ (z:Color p) ≠ y := by
  have ht : ({x,y} : Finset _).card < (univ : Finset (Color p)).card :=
    card_le_two.trans_lt (by rw [card_univ,ZMod.card]; exact p.right.three)
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨w.val,?_⟩
  simpa using hw

end FracDenom.Orbit
