/-
One matrix, of entries bounded by one. Each site has signed
sum d, and the last equation includes d in the total budget.
-/
import FracDenom.StretchCore

open SimpleGraph Finset
namespace FracDenom.Stretch.Model
open Excess Tables

variable {V M : Type} [DecidableEq V] [Fintype M] {G : SimpleGraph V} {r d D : ℕ}
    {S : Finset V} (C : Core G S r)

abbrev Row := Option C.Row
abbrev Col := Option (Option C.Col)

def weights (z : Col C → ℕ) (A : Finset C.sites) := z (some (some (.inl A)))

def matrix : Row C → Col C → ℤ
  | none,none => 1
  | none,some none => 1
  | none,some (some _) => 0
  | some (.inl _),none => -1
  | some (.inl _),some none => 0
  | some (.inl i),some (some (.inl A)) => 1 - 2*(if i ∈ A then 1 else 0)
  | some (.inl _),some (some (.inr _)) => 0
  | some (.inr i),some (some (.inl A)) => if wrong (C.len i) (C.src i) (C.dst i) A then 1 else 0
  | some (.inr i),some (some (.inr j)) => if j = i then 1 else 0
  | some (.inr _),_ => 0

def rhs : Row C → ℤ
  | none => 1
  | some (.inl _) => 0
  | some (.inr i) => C.len i

theorem unit (i : Row C) (j : Col C) : matrix C i j ^ 2 ≤ 1 := by
  rcases i with _|⟨_|_⟩ <;> rcases j with _|⟨_|⟨_|_⟩⟩ <;>
    simp only [matrix] <;> first | decide | split <;> decide

abbrev Valid (D : ℕ) (z : Col C → ℕ) := Point (matrix C) (rhs C) D z

variable (z : Col C → ℕ)

theorem budget :
    (∑ j, (matrix C none j : ℝ) * (z j : ℝ)) = (z none:ℝ)+z (some none) := by
  simp [Fintype.sum_option,matrix,add_comm]

theorem bias (v : C.sites) :
    (∑ j, (matrix C (some (.inl v)) j : ℝ) * (z j : ℝ)) =
    (count (weights C z):ℝ) - 2*load (weights C z) v - z none := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,matrix,count,load,weights,sub_mul,
    sum_sub_distrib,ite_mul,sum_filter,Finset.mul_sum]
  ring

theorem usage (i : C.links) :
    (∑ j, (matrix C (some (.inr i)) j : ℝ) * (z j : ℝ)) =
    (cost (weights C z) (C.len i) (C.src i) (C.dst i):ℝ) + z (some (some (.inr i))) := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,matrix,cost,weights,ite_mul,sum_filter]

theorem rules (o : C.sites) (D : ℕ) :
    Valid C D z ↔
      z none + z (some none) = D ∧
      Flat (load (weights C z) o) (z none) (weights C z) ∧
      ∀ i, cost (weights C z) (C.len i) (C.src i) (C.dst i) +
        z (some (some (.inr i))) = C.len i*D := by
  constructor
  · intro h
    have ht := h none
    rw [budget,rhs,Int.cast_one,mul_one] at ht
    have hh (v : C.sites) :
        count (weights C z) = 2*load (weights C z) v + z none := by
      have hv := h (some (.inl v))
      rw [bias,rhs,Int.cast_zero,mul_zero,sub_eq_zero,sub_eq_iff_eq_add'] at hv
      exact_mod_cast hv
    refine ⟨by exact_mod_cast ht,⟨hh o,fun v => by have := hh v; have := hh o; omega⟩,fun i => ?_⟩
    have he := h (some (.inr i))
    rw [usage,rhs,mul_comm (D:ℝ)] at he
    exact_mod_cast he
  rintro ⟨ht,hf,hu⟩ (_|⟨v|i⟩)
  · rw [budget,rhs,Int.cast_one,mul_one]; exact_mod_cast ht
  · rw [bias,rhs,Int.cast_zero,mul_zero,hf.size,hf.same v]; push_cast; ring
  rw [usage,rhs,mul_comm (D:ℝ)]; exact_mod_cast hu i

variable {m : ℕ}

omit [DecidableEq V] in
theorem dimensions (hp : S.card ≤ m+1) :
    Fintype.card (Row C) ≤ height r m ∧ Fintype.card (Col C) ≤ width r m := by
  obtain ⟨hr,hc⟩ := C.dimensions hp
  simp only [Row,Col,Fintype.card_option,height,width]; omega

end FracDenom.Stretch.Model
