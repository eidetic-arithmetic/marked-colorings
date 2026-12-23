/-
Summing the line inequalities globally, on a row, and on a cross counted without repetition.
-/
import FracDenom.BlocksAllowance

open Finset SimpleGraph
namespace FracDenom.Blocks


variable {I : Type} [Fintype I] {P Q R : I → ℕ} {m a b e x y z t d : ℕ}

variable (A : Allowance P Q m z)

def mass (P : I → ℕ) : ℕ := ∑ i, P i

def Allowance.transpose : Allowance Q P m z where
  E i j := A.E j i
  total := by rw [sum_comm]; exact A.total
  cell i j := by rw [add_comm (Q i)]; exact A.cell j i

theorem Allowance.row (i : I) :
    Fintype.card I*z ≤ Fintype.card I*P i + mass Q + ∑ j, A.E i j := by
  simpa only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,mass] using
    sum_le_sum (s := univ) (fun j _ => A.cell i j)

include A

theorem Allowance.full :
    Fintype.card I*(Fintype.card I*z) ≤
    Fintype.card I*mass P + Fintype.card I*mass Q + m := by
  have he := sum_le_sum (s := univ) (fun i _ => A.row i)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    smul_eq_mul,← mul_sum] at he
  exact he.trans (Nat.add_le_add_left A.total _)

theorem Allowance.bound (i : I) :
    Fintype.card I*z ≤ Fintype.card I*P i + mass Q + m :=
  (A.row i).trans (Nat.add_le_add_left (le_trans
    (single_le_sum (f := fun i => ∑ j, A.E i j) (fun _ _ => Nat.zero_le _) (mem_univ i))
    A.total) _)

theorem Allowance.cross (i j : I) :
    Fintype.card I*z + (Fintype.card I-1)*z ≤
      mass P + mass Q + (Fintype.card I-1)*(P i+Q j) + m := by
  classical
  have hh := sum_le_sum (s := univ.erase i) (fun u _ => A.cell u j)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,smul_eq_mul,smul_eq_mul] at hh
  have hs : P i + ∑ u ∈ univ.erase i, P u = mass P := add_sum_erase _ _ (mem_univ i)
  have he := A.total
  rw [← add_sum_erase _ _ (mem_univ i)] at he
  have hl : ∑ u ∈ univ.erase i, A.E u j ≤ ∑ u ∈ univ.erase i, ∑ v, A.E u v :=
    sum_le_sum (fun u _ => single_le_sum (f := A.E u) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hq := A.row i
  have hn : (Fintype.card I-1)*P i + P i = Fintype.card I*P i := by
    rw [← Nat.succ_mul,show (Fintype.card I-1).succ = Fintype.card I by
      have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩); omega]
  rw [mul_add]
  omega

end FracDenom.Blocks
