/-
Deleting large letters in conflict with the greedy selection
costs at most the whole sets of holes at the vertex in question.
-/
import FracDenom.SelectPool

open Finset SimpleGraph
namespace FracDenom.Selection.Counts
open Girth
variable {V Ω : Type} [Fintype V] [Fintype Ω] [DecidableEq Ω]
    {r n m D : ℕ} {R : SimpleGraph V} {C : Conflict V Ω r}
    (A : Counts C R n m) {f : V → Finset Ω} {x y : V} {a b : Ω}

def dropAt (f : V → Finset Ω) (x y : V) :=
  A.large x ∩ blocked C y x (f y)

noncomputable def drop (f : V → Finset Ω) (x : V) :=
  (nbr R x).biUnion (A.dropAt f x)

theorem mem_drop : a ∈ A.drop f x ↔
    ∃ y, R.Adj x y ∧ a ∈ A.large x ∧ ∃ b ∈ f y, a ∈ C.ban y x b := by
  simp only [drop,mem_biUnion,mem_nbr,dropAt,mem_inter,mem_blocked]

theorem cost_at (hf : ∀ v, f v ⊆ A.pool D v ∧ (f v).card = A.need v)
    (h : R.Adj x y) : D*n*(A.dropAt f x y).card ≤ A.holes x := by
  rcases (A.dropAt f x y).eq_empty_or_nonempty with he | ⟨c,hc⟩
  · simp [he]
  obtain ⟨hb,hc'⟩ := mem_inter.mp hc
  obtain ⟨a,ha,he⟩ := mem_blocked.mp hc'
  calc
    _ ≤ D*n*(r*(f y).card) :=
      Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans (width ..))
    _ = D*r*n*A.need y := by rw [(hf y).2]; ring
    _ ≤ _ := A.veto h.symm ((hf y).1 ha) hb he

theorem cost (hd : DegLE R D) (hf : ∀ v, f v ⊆ A.pool D v ∧ (f v).card = A.need v)
    (x : V) : n*(A.drop f x).card ≤ A.holes x := by
  rcases (nbr R x).eq_empty_or_nonempty with he | he
  · simp [drop,he]
  refine Nat.le_of_mul_le_mul_left ?_ ((card_pos.mpr he).trans_le (degree hd x))
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  exact sum_cap _ (degree hd x) (fun _ hy => A.cost_at hf (mem_nbr.mp hy))

theorem universal (hm : 0 < m)
    (hf : ∀ v, f v ⊆ A.pool D v ∧ (f v).card = A.need v)
    (ha : A.a x a = n) : a ∈ A.large x \ A.drop f x := by
  have hl : a ∈ A.large x := A.mem_large.mpr (by rw [ha]; exact Nat.le_mul_of_pos_left _ hm)
  refine mem_sdiff.mpr ⟨hl,?_⟩
  intro hd
  obtain ⟨y,h,_,b,hb,hc⟩ := A.mem_drop.mp hd
  have hp := (A.mem_pool.mp ((hf y).1 hb)).1.2
  have ht := A.gap h.symm hc hp (A.mem_large.mp hl)
  omega

end FracDenom.Selection.Counts
