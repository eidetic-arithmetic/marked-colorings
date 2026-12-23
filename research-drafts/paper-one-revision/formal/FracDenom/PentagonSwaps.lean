/-
A swap at distance five changes at most two positions.
At one particular time it changes at most one.
-/
import FracDenom.PentagonExchanges

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}

theorem swap_eq (σ : Equiv.Perm (Name a)) (z : ℕ) (x y : Name a)
    (h : i ∉ diff (stage a z x) (stage a z y)) :
    panel σ z i = panel (σ * Equiv.swap x y) z i := by
  apply Subtype.ext
  ext v
  obtain ⟨u,rfl⟩ := (σ * Equiv.swap x y).surjective v
  rw [reads (σ * Equiv.swap x y),Equiv.Perm.mul_apply,reads,Equiv.swap_apply_def]
  rw [mem_diff,not_not] at h
  split_ifs with e f
  · rw [e,h]
  · rw [f,h]
  rfl

theorem five_gap (ha : 0 < a) (x : Name a) (z : ℕ) :
    ((x+5)-(z:Name a)).val = ((x-(z:Name a)).val+5)%size a := by
  have hh : (5 : Name a).val = 5 := by
    simpa using ZMod.val_natCast_of_lt (n := size a) (a := 5) (by unfold size; omega)
  rw [add_sub_right_comm,ZMod.val_add,hh]

theorem close_swap (ha : 0 < a) (x : Name a) (z : ℕ) :
    (diff (stage a z x) (stage a z (x+5))).card ≤ 2 := by
  have hn : 5 < size a := by unfold size; omega
  have hx := ZMod.val_lt (x-(z:Name a))
  rw [stage,stage,five_gap ha]
  generalize (x-(z:Name a)).val = d at *
  by_cases hd : d+5 < size a
  · rw [Nat.mod_eq_of_lt hd,tile,tile,Nat.cast_add,show ((5:ℕ):Site) = 0 by decide,add_zero]
    exact (show ∀ (i : Site) (b c : Bool),
      (diff (i,b) (i,c)).card ≤ 2 by decide +kernel) _ _ _
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hd),Nat.mod_eq_of_lt (by omega),
      tile,tile,Nat.cast_sub (le_of_not_gt hd),Nat.cast_add,
      show ((5:ℕ):Site) = 0 by decide,add_zero,mod_five,
      decide_eq_true (show 0 < d by omega)]
  have hv : -(2*((z:Site)+(d-3))) = -(2*((z:Site)+d))+1 := by
    rw [← add_sub_assoc,mul_sub,show (2:Site)*3 = 1 by decide]; abel
  rw [hv]
  exact (show ∀ (i : Site) (b : Bool),
    (diff (i,true) (i+1,b)).card ≤ 2 by decide +kernel) _ _

theorem near_swap (ha : 0 < a) (x : Name a) :
    next (stage a x.val x) (stage a x.val (x+5)) := by
  have hv : (x-(x.val:Name a)).val = 0 := by simp
  rw [current hv,stage,five_gap ha,hv,Nat.zero_add,Nat.mod_eq_of_lt (by unfold size; omega),
    tile,show ((5:ℕ):Site) = 0 by decide,add_zero]
  exact (show ∀ i : Site, next (i,false) (i,true) by unfold next; decide +kernel) _

end FracDenom.Pentagon
