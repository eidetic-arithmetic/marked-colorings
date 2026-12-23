/-
Explicit exponential bound for the common start and a finite
generating set for tight folds. Both use the same local tables.
-/
import FracDenom.TreePieces
import FracDenom.TableTransfer

open SimpleGraph
namespace FracDenom.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t s k N : ℕ}

theorem start_bound (t N : ℕ) :
    start t N ≤ (2^(t+1)+1)*N*limit t N := by
  have h := Nat.mul_le_mul (Nat.sub_le (height t N) 1) (Nat.sub_le (size t N) 1)
  apply h.trans
  rw [size,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)

theorem start_pow (t N : ℕ) : start t N ≤ 2^((5*2^t+1)*N) := by
  apply (start_bound t N).trans
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := (2^(t+1)+1)*N)).le (limit_pow t N)).trans ?_
  rw [← pow_add,pow_succ]
  exact le_of_eq (congrArg ((2:ℕ) ^ ·) (by ring))

theorem tight_slice (f : TightFold G s) (j : PriceSeries.Slice (foldPrice G) s k) :
    TightFold G k ∧ TightFold G (s-k) := by
  have h := foldPrice.tight_iff.mp f
  rw [j.2,Nat.cast_add] at h
  have g : (↑(s-k:ℕ):ℝ) = s-k := Nat.cast_sub j.1
  have a := foldPrice.lower G k
  have b := foldPrice.lower G (s-k)
  rw [g] at b
  rw [foldPrice.tight_iff,foldPrice.tight_iff,g]
  constructor <;> linarith

theorem generators [Nonempty V] (h : TreewidthLE G t) :
    tightScales G = AddSubmonoid.closure {s | TightFold G s ∧ s ≤ size t (Fintype.card V)} := by
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr fun _ u => u.1)
  intro s hs
  change TightFold G s at hs
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases e : s ≤ size t (Fintype.card V)
    · exact AddSubmonoid.subset_closure ⟨hs,e⟩
    obtain ⟨k,f,u,v⟩ := tree_pieces h s (by omega)
    obtain ⟨a,b⟩ := tight_slice hs f
    have g := ih k u a
    have l := AddSubmonoid.add_mem _ g (AddSubmonoid.subset_closure
      (s := {s | TightFold G s ∧ s ≤ size t (Fintype.card V)})
      (show TightFold G (s-k) ∧ s-k ≤ size t (Fintype.card V) from ⟨b,by omega⟩))
    rwa [Nat.add_sub_of_le u.le] at l

end FracDenom.Tree
