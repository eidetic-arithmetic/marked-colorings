/-
Group moves by coordinate. A circuit in one coordinate reads
the ordinary winding of that factor.
-/
import FracDenom.PentagonGrid

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} [DecidableEq I] {F : (I → ℕ) → State}
    {x N : I → ℕ} {u v : List I}

def blocks (N : I → ℕ) (u : List I) := u.flatMap fun i => List.replicate (N i) i

theorem along_step (i : I) (n : ℕ) : along i (n+1) = along i n + along i 1 := by
  funext j
  by_cases h : i = j <;> simp [along,h]

theorem end_repeat (i : I) (n : ℕ) : endAt (List.replicate n i) = along i n := by
  funext j
  simp [endAt,List.count_replicate,along]

theorem repeated (F : (I → ℕ) → State) (x : I → ℕ) (i : I) (n : ℕ) :
    run F x (List.replicate n i) = winding (fun r => F (x + along i r)) n := by
  induction n with
  | zero => simp [run,winding]
  | succ n ih =>
    rw [List.replicate_add,join,end_repeat,ih,winding,winding,sum_range_succ]
    rw [List.replicate_one,run,run,add_zero,along_step i n,← add_assoc]

theorem length_blocks (N : I → ℕ) (u : List I) (j : I) :
    endAt (blocks N u) j = u.count j * N j := by
  induction u with
  | nil => simp [endAt,blocks]
  | cons i u ih =>
    rw [blocks,List.flatMap_cons,end_add,end_repeat]
    change along i (N i) j + endAt (blocks N u) j = _
    by_cases h : i = j
    · subst j; simp [ih,along,add_mul,add_comm]
    simp [ih,along,h]

theorem blocks_total (u : List I) (N : I → ℕ) :
    ∀ F : (I → ℕ) → State, (∀ x i,
      winding (fun r => F (x + along i r)) (N i) = 0) →
      ∀ x, run F x (blocks N u) = 0 := by
  intro F h
  induction u with
  | nil => simp [blocks,run]
  | cons i u ih =>
    intro x
    rw [blocks,List.flatMap_cons,join,repeated,h]
    exact (zero_add _).trans (ih _)

theorem complete [Fintype I] (N : I → ℕ) :
    endAt (blocks N univ.toList) = N := by
  funext i
  rw [length_blocks,List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ i))]
  exact one_mul _

end FracDenom.Pentagon
