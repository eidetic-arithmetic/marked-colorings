/-
A set of chosen letters excludes at most r times its size.
When it consists of large letters, each excluded occurrence
costs m holes and every hole is charged at most r times.
-/
import FracDenom.SelectData

open Finset SimpleGraph
namespace FracDenom.Selection
open Girth

variable {V Ω I : Type} {r n m D : ℕ} {R : SimpleGraph V} {C : Conflict V Ω r}
    {x y : V} {a b : Ω} {S : Finset Ω}

theorem sum_cap (f : I → ℕ) {T : Finset I} {k w : ℕ} (ht : T.card ≤ k)
    (h : ∀ x ∈ T, f x ≤ w) : ∑ x ∈ T, f x ≤ k*w :=
  (sum_le_card_nsmul _ _ _ h).trans (by simpa using Nat.mul_le_mul_right w ht)

theorem degree [Fintype V] (hd : DegLE R D) (x : V) : (nbr R x).card ≤ D :=
  (card_nbr R x).trans_le (hd x)

variable [DecidableEq Ω]

theorem union_weight (f : Ω → ℕ) (T : Finset I) (A : I → Finset Ω) :
    ∑ c ∈ T.biUnion A, f c ≤ ∑ i ∈ T, ∑ c ∈ A i, f c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact ((Nat.le_add_right ..).trans_eq
      (sum_union_inter (s₁ := A i) (s₂ := T.biUnion A) (f := f))).trans
      (Nat.add_le_add_left ih _)

def blocked (C : Conflict V Ω r) (x y : V) (S : Finset Ω) := S.biUnion (C.ban x y)

theorem mem_blocked : b ∈ blocked C x y S ↔ ∃ a ∈ S, b ∈ C.ban x y a :=
  mem_biUnion

theorem width (C : Conflict V Ω r) (x y : V) (S : Finset Ω) :
    (blocked C x y S).card ≤ r*S.card := by
  rw [mul_comm r]
  exact card_biUnion_le.trans (sum_cap _ le_rfl (fun a _ => C.width x y a))

namespace Counts
variable [Fintype Ω] (A : Counts C R n m)

def large (x : V) := univ.filter fun c => n ≤ m*A.a x c
def holes (x : V) := ∑ c ∈ A.large x, (n-A.a x c)
def total (x : V) := ∑ c ∈ (A.large x)ᶜ, A.a x c
def need (x : V) := A.total x / n

omit [DecidableEq Ω] in
@[simp] theorem mem_large : a ∈ A.large x ↔ n ≤ m*A.a x a := by simp [large]

omit [DecidableEq Ω] in
theorem safe (hn : 0 < n) : Compatible C R A.large := by
  intro v w h c hc d hd he
  have hu := (A.mem_large.mp hc)
  have hp : 0 < A.a v c := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hu; omega)
  have := A.gap h he hp (A.mem_large.mp hd)
  omega

omit [DecidableEq Ω] in
theorem charge (h : R.Adj x y) (hb : b ∈ A.large y) :
    ∑ c ∈ C.ban y x b, m*A.a x c ≤ r*(n-A.a y b) := by
  refine sum_cap _ (C.width ..) (fun c hc => ?_)
  by_cases hp : 0 < A.a x c
  · exact (A.gap h (C.rev hc) hp (A.mem_large.mp hb)).le
  simp [Nat.eq_zero_of_not_pos hp]

theorem loss (h : R.Adj x y) :
    ∑ c ∈ blocked C y x (A.large y), m*A.a x c ≤ r*A.holes y := by
  rw [holes,mul_sum]
  exact (union_weight _ _ _).trans (sum_le_sum fun _ hb => A.charge h hb)

end Counts
end FracDenom.Selection
