/-
Integral projection from counts alone. Large letters pay for
deletions, and rare letters are rounded down only once.
-/
import FracDenom.SelectDelete
import FracDenom.SelectGreedy

open Finset SimpleGraph
namespace FracDenom.Selection.Counts
open Girth
variable {V Ω : Type} [Fintype V] [Fintype Ω] [DecidableEq Ω]
    {r n m D : ℕ} {R : SimpleGraph V} {C : Conflict V Ω r}
    (A : Counts C R n m) {f : V → Finset Ω} {x y : V} {a b : Ω}

theorem saved (hd : DegLE R D) (hf : ∀ v, f v ⊆ A.pool D v ∧ (f v).card = A.need v)
    (x : V) : ∑ c ∈ A.large x, A.a x c ≤ n*(A.large x \ A.drop f x).card := by
  have h : A.drop f x ⊆ A.large x := by
    intro c hc
    obtain ⟨y,_,hl,_⟩ := A.mem_drop.mp hc
    exact hl
  have he := congrArg (n * ·) (card_sdiff_add_card_eq_card h)
  rw [mul_add] at he
  have e : (∑ c ∈ A.large x, A.a x c) + A.holes x = n*(A.large x).card := by
    rw [holes,← sum_add_distrib]
    simp_rw [Nat.add_sub_of_le (A.bound x _)]
    simp [mul_comm]
  have := A.cost hd hf x
  omega

noncomputable def chosen (f : V → Finset Ω) (x : V) :=
  A.large x \ A.drop f x ∪ f x

theorem lower (hd : DegLE R D) (hn : 0 < n)
    (hf : ∀ v, f v ⊆ A.pool D v ∧ (f v).card = A.need v) (x : V) :
    (∑ c, A.a x c)/n ≤ (A.chosen f x).card := by
  have h : Disjoint (A.large x \ A.drop f x) (f x) :=
    disjoint_left.mpr fun _ ha hb =>
      (A.mem_pool.mp ((hf x).1 hb)).1.1 (mem_sdiff.mp ha).1
  rw [chosen,card_union_of_disjoint h,(hf x).2,← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul hn,mul_comm,Nat.succ_eq_add_one,add_assoc,mul_add,
    ← sum_add_sum_compl (A.large x)]
  exact Nat.add_lt_add_of_le_of_lt (A.saved hd hf x) (Nat.lt_mul_div_succ _ hn)

theorem valid (hn : 0 < n) (he : Compatible C R f) : Compatible C R (A.chosen f) := by
  intro v w e c hc d hd ht
  rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp hd with hd|hd
  · exact A.safe hn e (mem_sdiff.mp hc).1 (mem_sdiff.mp hd).1 ht
  · exact (mem_sdiff.mp hc).2 (A.mem_drop.mpr
      ⟨w,e,(mem_sdiff.mp hc).1,d,hd,C.rev ht⟩)
  · exact (mem_sdiff.mp hd).2 (A.mem_drop.mpr ⟨v,e.symm,(mem_sdiff.mp hd).1,c,hc,ht⟩)
  · exact he e hc hd ht

theorem project (hd : DegLE R D) (hn : 0 < n) (hm : D*r*(D*r)+D*r+1 ≤ m) :
    ∃ F : V → Finset Ω, Compatible C R F ∧
      ∀ x, (∑ c, A.a x c)/n ≤ (F x).card ∧
        (∀ c, A.a x c = n → c ∈ F x) ∧ (∀ c ∈ F x, 0 < A.a x c) := by
  obtain ⟨f,hf,he⟩ := greedy C hd (A.enough hd hn hm)
  refine ⟨_,A.valid hn he,fun x => ⟨A.lower hd hn hf x,?_,?_⟩⟩
  · exact fun _ hc => mem_union.mpr (Or.inl (A.universal (by omega) hf hc))
  intro c hc
  rcases mem_union.mp hc with h | h
  · have ht := A.mem_large.mp (mem_sdiff.mp h).1
    exact Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at ht; omega
  · exact (A.mem_pool.mp ((hf x).1 h)).1.2

end FracDenom.Selection.Counts
