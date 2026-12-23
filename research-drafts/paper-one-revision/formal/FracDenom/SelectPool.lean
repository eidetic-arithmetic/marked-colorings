/-
Enough rare letters survive the veto of every neighbor
whose large letters have too few holes to pay for a deletion.
-/
import FracDenom.SelectBlock

open Finset SimpleGraph
namespace FracDenom.Selection.Counts
open Girth
variable {V Ω : Type} [Fintype V] [Fintype Ω] [DecidableEq Ω]
    {r n m D : ℕ} {R : SimpleGraph V} {C : Conflict V Ω r}
    (A : Counts C R n m) {x y : V} {a : Ω}

noncomputable def poor (D : ℕ) (x : V) :=
  (nbr R x).filter fun y => A.holes y < D*r*n*A.need x

noncomputable def rejected (D : ℕ) (x : V) :=
  (A.poor D x).biUnion fun y => blocked C y x (A.large y)

noncomputable def pool (D : ℕ) (x : V) :=
  ((A.large x)ᶜ.filter fun a => 0 < A.a x a) \ A.rejected D x

theorem mem_pool : a ∈ A.pool D x ↔
    (a ∉ A.large x ∧ 0 < A.a x a) ∧ a ∉ A.rejected D x := by
  simp [pool]

theorem veto (h : R.Adj x y) (ha : a ∈ A.pool D x)
    {b : Ω} (hb : b ∈ A.large y) (hc : b ∈ C.ban x y a) :
    D*r*n*A.need x ≤ A.holes y :=
  le_of_not_gt fun e => (A.mem_pool.mp ha).2 (mem_biUnion.mpr
    ⟨y,mem_filter.mpr ⟨mem_nbr.mpr h,e⟩,mem_blocked.mpr ⟨_,hb,C.rev hc⟩⟩)

theorem excluded (hd : DegLE R D) (x : V) :
    ∑ c ∈ A.rejected D x, m*A.a x c ≤ D*r*(D*r)*n*A.need x := by
  refine (union_weight _ _ _).trans ?_
  rw [show D*r*(D*r)*n*A.need x = D*(r*(D*r*n*A.need x)) by ring]
  refine sum_cap _ ((card_filter_le _ _).trans (degree hd x)) ?_
  intro y hy
  obtain ⟨he,hp⟩ := mem_filter.mp hy
  exact (A.loss (mem_nbr.mp he)).trans (Nat.mul_le_mul_left r hp.le)

theorem accounted (hd : DegLE R D) (x : V) :
    m*A.total x ≤ (A.pool D x).card*n + D*r*(D*r)*n*A.need x := by
  let S := (A.large x)ᶜ.filter fun a => 0 < A.a x a
  have hS : S ⊆ A.pool D x ∪ A.rejected D x := by
    intro a ha
    by_cases h : a ∈ A.rejected D x
    · exact mem_union.mpr (Or.inr h)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,h⟩))
  have ht : A.total x = ∑ a ∈ S, A.a x a := by
    symm
    refine sum_subset (filter_subset ..) ?_
    intro a ha he
    exact Nat.eq_zero_of_not_pos (fun hp => he (mem_filter.mpr ⟨ha,hp⟩))
  rw [ht,mul_sum]
  refine (sum_le_sum_of_subset hS).trans ?_
  refine ((Nat.le_add_right ..).trans_eq (sum_union_inter (s₁ := A.pool D x) (s₂ := A.rejected D x) (f := fun c => m*A.a x c))).trans ?_
  exact Nat.add_le_add (sum_cap _ le_rfl fun a ha =>
    (lt_of_not_ge (fun hn => (A.mem_pool.mp ha).1.1 (A.mem_large.mpr hn))).le) (A.excluded hd x)

theorem enough (hd : DegLE R D) (hn : 0 < n) (hm : D*r*(D*r)+D*r+1 ≤ m) (x : V) :
    (D*r+1)*A.need x ≤ (A.pool D x).card := by
  refine Nat.le_of_mul_le_mul_right ?_ hn
  refine Nat.le_of_add_le_add_right (b := D*r*(D*r)*n*A.need x) ?_
  calc
    _ = (D*r*(D*r)+D*r+1)*(A.need x*n) := by ring
    _ ≤ m*A.total x := Nat.mul_le_mul hm (Nat.div_mul_le_self _ _)
    _ ≤ _ := A.accounted hd x

end FracDenom.Selection.Counts
