/-
A family of pairwise distinguishable observations on graphs
of order at most N, with a fixed number of ordered marks.
-/
import FracDenom.ShapeCount

open Finset SimpleGraph
namespace FracDenom.Shape

variable {V I A : Type} {w n N k : ℕ}

theorem bits (w n k : ℕ) :
    bound w n * n^k ≤ 2^((2*w+3+k)*n+1) := by
  have h : w+1 ≤ 2^w := Nat.lt_two_pow_self
  have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_two_pow (2*n+1) n)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^(w+1)) h) n))
    (Nat.pow_le_pow_left (show n ≤ 2^n from Nat.lt_two_pow_self.le) k)
  apply t.trans
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun x : ℕ => 2^x) (by ring))

abbrev Question (A I : Type) :=
  ∀ n, SimpleGraph (Fin n) → (A → Fin n) → I → Prop

def Distinct (R : Question A I) := ∀ {n} {G H : SimpleGraph (Fin n)} {P Q : A → Fin n}
    {i j : I}, R n G P i → R n H Q j → ∀ e : Equiv.Perm (Fin n),
      (∀ v u, H.Adj (e v) (e u) ↔ G.Adj v u) → (∀ x, e (P x) = Q x) → i = j

def Possible (R : Question A I) (w n : ℕ) (i : I) :=
  ∃ (G : SimpleGraph (Fin n)) (P : A → Fin n), TreewidthLE G w ∧ R n G P i

variable [Fintype A] {R : Question A I}

theorem Distinct.fixed (f : Distinct R) (s : Finset I) (u : ∀ i ∈ s, Possible R w n i) :
    #s ≤ bound w n * n^(Fintype.card A) := by
  choose G P g h using fun i : s => u i i.property
  have d : marked G P := fun i j e a b => Subtype.ext (f (h i) (h j) e a b)
  simpa using count G P d g

theorem Distinct.small (f : Distinct R) (s : Finset I)
    (u : ∀ i ∈ s, ∃ n ≤ N, Possible R w n i) :
    #s ≤ 2^((2*w+4+Fintype.card A)*N+1) := by
  classical
  let T := fun n => s.filter (Possible R w n)
  have v : s ⊆ (range (N+1)).biUnion T := by
    intro i e
    obtain ⟨n,h,g⟩ := u i e
    exact mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),mem_filter.mpr ⟨e,g⟩⟩
  let k := Fintype.card A
  have b : ∀ n ∈ range (N+1), #(T n) ≤ 2^((2*w+3+k)*N+1) := by
    intro n e
    apply (f.fixed (w := w) (n := n) (T n) (fun _ g => (mem_filter.mp g).2)).trans
    apply (bits _ _ _).trans
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp e))) _)
  apply ((card_le_card v).trans card_biUnion_le).trans
  apply (sum_le_sum b).trans
  rw [sum_const,card_range,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (show N+1 ≤ 2^N from Nat.lt_two_pow_self)).trans
  rw [← pow_add]
  unfold k
  exact le_of_eq (congrArg (fun x : ℕ => 2^x) (by ring))

theorem Distinct.hard [Fintype I] (f : Distinct R)
    (h : 2^((2*w+4+Fintype.card A)*N+1) < Fintype.card I) :
    ∃ i, ∀ n ≤ N, ¬ Possible R w n i := by
  by_contra! e
  have := f.small univ (w := w) (N := N) fun i _ => e i
  rw [card_univ] at this
  exact h.not_ge this

end FracDenom.Shape
