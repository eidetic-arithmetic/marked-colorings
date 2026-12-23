/-
Share one binary tree across the prescribed scales. The visible
overlap test can be added independently.
-/
import FracDenom.CoinProject

open Finset
namespace FracDenom.Coins
open Exchange Rounded Quota

variable {T : Finset ℕ} {S : AddSubmonoid ℕ} {D : Band} {d h N : ℕ}

def order (D : Band) (h r : ℕ) := 63+175*(67+180*D.bits+1255*work h r)

theorem prescribe (a : Compatible D S) (e : AddSubmonoid.closure (T : Set ℕ) = S)
    (c : ∀ p ∈ T, 0 < p ∧ p < 2^h) (hn : order D h #T ≤ N) :
    GraphData D S N := by
  have g := (test c).close (fun p u => (c p u).1)
  rw [e] at g
  obtain ⟨G,i,j,w⟩ := install D g (live _ a.1) (N := N) (by unfold order at hn; omega)
  exact ⟨G,i,j,w,exact_grades w a⟩

def cost (D : Band) (r d : ℕ) := 63+175*(67+180*D.bits+1255*(r*(d+2)))

theorem shared (a : Compatible D S) (e : AddSubmonoid.closure (T : Set ℕ) = S)
    (c : ∀ p ∈ T, 0 < p ∧ p ≤ #T * 2^d) (hn : cost D #T d ≤ N) :
    GraphData D S N := by
  have r : 0 < #T := by
    by_contra! g
    have u := card_eq_zero.mp (Nat.eq_zero_of_le_zero g)
    apply a.1
    rw [← e,u,coe_empty,AddSubmonoid.closure_empty]
  let i := Nat.log 2 #T
  have f := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) #T)
    (Nat.two_pow_pos d)
  rw [← pow_add] at f
  apply prescribe (h := i+1+d) a e (fun p g => ⟨(c p g).1,(c p g).2.trans_lt f⟩)
  have b := sparse (i+1+d) _ r
  rw [show 1+(i+1+d-Nat.log 2 #T) = d+2 by unfold i; omega] at b
  unfold cost at hn
  unfold order
  omega

theorem free_scales (a : T.Nonempty) (c : ∀ p ∈ T, 0 < p ∧ p ≤ #T * 2^d)
    (hn : cost Rounded.free #T d ≤ N) :
    GraphData Rounded.free (AddSubmonoid.closure (T : Set ℕ)) N := by
  have s : AddSubmonoid.closure (T : Set ℕ) ≠ ⊥ := by
    obtain ⟨p,g⟩ := a
    intro e
    have h : p ∈ AddSubmonoid.closure (T : Set ℕ) := AddSubmonoid.subset_closure g
    rw [e, AddSubmonoid.mem_bot] at h
    exact (c p g).1.ne' h
  exact shared ⟨s,fun m _ => free_fits m⟩ rfl c hn

end FracDenom.Coins
