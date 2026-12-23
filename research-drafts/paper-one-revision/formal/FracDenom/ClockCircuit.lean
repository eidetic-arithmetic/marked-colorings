/-
Some factor circuit has nonzero wind. Repeat one common
rotation a full period before grouping the moves.
-/
import FracDenom.ClockBlocks

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {H : ℕ} {I : Type} [DecidableEq I] {F : (I → ℕ) → Site H}
    {x N : I → ℕ} {u v : List I}

def laps (u : List I) (r : ℕ) : List I := (List.replicate r u).flatten

theorem end_laps (u : List I) (r : ℕ) (i : I) :
    endAt (laps u r) i = r * endAt u i := by
  induction r with
  | zero => simp [laps,endAt]
  | succ r ih =>
    rw [laps,List.replicate_succ,List.flatten_cons,end_add,Pi.add_apply]
    rw [Nat.succ_mul,add_comm]
    exact congrArg (· + endAt u i) ih

theorem translates (h : ∀ x, F (x+N) = F x-1) (u : List I) (x : I → ℕ) :
    run F (x+N) u = run F x u := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih =>
    rw [run,run,add_right_comm x N,h,h,jump_slide,ih]

theorem laps_total (h : ∀ x, F (x+N) = F x-1) (he : endAt u = N)
    (r : ℕ) (x : I → ℕ) : run F x (laps u r) = r * run F x u := by
  induction r generalizing x with
  | zero => simp [laps,run]
  | succ r ih =>
    have e : laps u (r+1) = u ++ laps u r := by simp [laps,List.replicate_succ]
    rw [e,join,he,ih,translates h,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem circuit [Fintype I] (d : Grid F) (h : ∀ x, F (x+N) = F x-1) :
    ∃ i x, wind (fun r => F (x+along i r)) (period H*N i) ≠ 0 := by
  let w := blocks N univ.toList
  have he : endAt w = N := complete N
  have hn : run F 0 w ≠ 0 := by
    have hh := path_code F 0 w
    intro hn
    rw [hn,Int.cast_zero,he,h,sub_right_comm,sub_self,zero_sub] at hh
    exact not_zero (le_trans (by decide) d.wide) (neg_eq_zero.mp hh.symm)
  by_contra! hu
  let M (i : I) := period H*N i
  have hm : (laps w (period H)).Perm (blocks M univ.toList) := by
    apply List.perm_iff_count.mpr
    intro i
    change endAt _ i = endAt _ i
    rw [end_laps,he,complete]
  have hh := (route d hm 0).trans (blocks_total _ M F (fun x i => hu i x) 0)
  rw [laps_total h he] at hh
  exact hn ((mul_eq_zero.mp hh).resolve_left (by unfold period; omega))

end FracDenom.OddPal
