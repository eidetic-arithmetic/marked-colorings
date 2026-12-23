/-
Total number of digits beyond a cutoff in a decreasing family
of lengths. Increasing the cutoff by one loses at most M/2^d
digits, so the whole excess is bounded by twice that number.
-/
import FracDenom.FanJoin

open Finset
namespace FracDenom.Fan

def tail (N d s : ℕ) := Nat.clog 2 (N/s) - d
def fee (N d s : ℕ) := (N/s) * tail N d s

theorem short_tail (N d s : ℕ) (h : N/2^d < s) : tail N d s = 0 := by
  apply Nat.sub_eq_zero_of_le
  apply Nat.clog_le_of_le_pow
  have f : ¬ s ≤ N/2^d := h.not_ge
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos d),mul_comm] at f
  by_contra! e
  exact f ((Nat.le_div_iff_mul_le ((Nat.zero_le _).trans_lt h)).mp e.le)

theorem drop (N d : ℕ) :
    ∑ s ∈ Icc 1 N, tail N d s ≤ (∑ s ∈ Icc 1 N, tail N (d+1) s) + N/2^d := by
  have h (s : ℕ) (_ : s ∈ Icc 1 N) : tail N d s ≤
      tail N (d+1) s + (if s ≤ N/2^d then 1 else 0) := by
    split
    · unfold tail; omega
    rename_i e
    rw [short_tail N d s (by omega)]
    exact Nat.zero_le _
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply Nat.add_le_add_left
  have x : ((Icc 1 N).filter fun s => s ≤ N/2^d) ⊆ Icc 1 (N/2^d) := by
    intro s f
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp f).1).1,(mem_filter.mp f).2⟩
  simpa [Nat.card_Icc] using card_le_card x

theorem tails (N d : ℕ) : ∑ s ∈ Icc 1 N, tail N d s ≤ 2*(N/2^d) := by
  have h (i : ℕ) : ∀ j, Nat.clog 2 N ≤ j+i →
      ∑ s ∈ Icc 1 N, tail N j s ≤ 2*(N/2^j) := by
    induction i with
    | zero =>
      intro j b
      have g (s : ℕ) : tail N j s = 0 := Nat.sub_eq_zero_of_le
        ((Nat.clog_mono_right _ (Nat.div_le_self N s)).trans (by omega))
      simp [g]
    | succ i ih =>
      intro j b
      apply (drop N j).trans
      have e := ih (j+1) (by omega)
      rw [pow_succ,← Nat.div_div_eq_div_mul] at e
      omega
  exact h (Nat.clog 2 N) d (by omega)

theorem fee_one (N d : ℕ) : fee N d 1 ≤ 2*(N*(N/2^d)) := by
  by_cases e : 1 ≤ N
  · have h := (single_le_sum (s := Icc 1 N) (f := tail N d)
      (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl,e⟩)).trans (tails N d)
    unfold fee
    rw [Nat.div_one,mul_left_comm 2 N]
    exact Nat.mul_le_mul_left N h
  simp [show N = 0 by omega,fee]

end FracDenom.Fan
