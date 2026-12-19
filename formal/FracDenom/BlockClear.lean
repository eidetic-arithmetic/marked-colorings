/-
Recovering the pivot columns does not change the denominator.
The bound counts only the rows outside the block equations.
-/
import FracDenom.BlockDelete

open Finset
namespace FracDenom.Blocks
noncomputable section
open Classical LPBasis

variable {C B U : Type} [Fintype C] [Fintype B] [DecidableEq B] [Fintype U]
    {l : C → B} {o : B} {z : B → ℕ} {x : C → ℝ} {q : ℕ}

def Fixed (l : C → B) (o : B) (z : B → ℕ) (x : C → ℝ) :=
  ∀ b, b ≠ o → ∑ j ∈ univ.filter (fun j => l j = b), x j = z b

def used (o : B) (z : B → ℕ) := univ.filter (fun b => b ≠ o ∧ z b ≠ 0)

theorem overhead (he : Fixed l o z x) (hp : ∀ j, 0 < x j) :
    Fintype.card C ≤ (used o z).card + Fintype.card (Rest l o) := by
  let P := {j // pivot l o j}
  have hm (j : P) : l j.val ∈ used o z := by
    obtain ⟨b,hb,h⟩ := j.property
    have hn : l j.val = b := h ▸ label l o b hb
    have hq : x j.val ≤ z b := by
      rw [← he b hb.1]
      exact single_le_sum (fun i _ => (hp i).le) (mem_filter.mpr ⟨mem_univ _,hn⟩)
    rw [hn]
    exact mem_filter.mpr ⟨mem_univ _,hb.1,fun hz => by
      rw [hz,Nat.cast_zero] at hq; exact (hp _).not_ge hq⟩
  let f : P → ↥(used o z) := fun j => ⟨_,hm j⟩
  have hf : Function.Injective f := by
    intro i j hij
    have e : l i.val = l j.val := congrArg Subtype.val hij
    obtain ⟨b,hb,h⟩ := i.property
    obtain ⟨b',hb',h'⟩ := j.property
    rw [← h,← h',label l o,label l o] at e
    subst b'
    exact Subtype.ext (h.symm.trans h')
  have hc : Fintype.card {j // pivot l o j} ≤ (used o z).card := by
    simpa using Fintype.card_le_of_injective f hf
  unfold Rest
  rw [Fintype.card_subtype_compl]
  omega

def debit (l : C → B) (o : B) (z : B → ℕ) (f : C → ℤ) :=
  ∑ b, center l o f b * z b

theorem eliminate (he : Fixed l o z x) (f : C → ℤ) :
    ∑ j, (f j : ℝ)*x j =
    (∑ j : Rest l o, ((diff l o f j : ℤ) : ℝ)*x j.val) + debit l o z f := by
  let g (j : C) := ((f j : ℝ) - ((center l o f (l j) : ℤ) : ℝ))*x j
  have hg : ∑ j : Rest l o, ((diff l o f j : ℤ) : ℝ)*x j.val = ∑ j, g j := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro j hj
      have h : pivot l o j := by
        by_contra h
        exact hj ⟨⟨j,h⟩,rfl⟩
      simp [g,pinned l o h]
    · intro j; simp [g,diff]
  have hc : (debit l o z f : ℝ) = ∑ j, ((center l o f (l j) : ℤ) : ℝ)*x j := by
    rw [debit,Int.cast_sum,← sum_fiberwise univ l (fun j => ((center l o f (l j) : ℤ) : ℝ)*x j)]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = o
    · have hz : center l o f b = 0 := by simp [center,live,hb]
      rw [hz,zero_mul,Int.cast_zero]
      exact (sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2,hz]; simp).symm
    rw [Int.cast_mul,Int.cast_natCast,← he b hb,mul_sum]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [hg,hc,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold g; ring

theorem restore (he : Fixed l o z x) (hn : ∀ j, 0 ≤ x j)
    (hc : Clears q (fun j : Rest l o => x j.val)) : Clears q x := by
  choose n h using hc
  have hw (f : C → ℤ) : ∃ d : ℤ, (q:ℝ)*(∑ j, (f j:ℝ)*x j) = d := by
    refine ⟨(∑ j : Rest l o, (diff l o f j : ℤ)*n j) + q * debit l o z f,?_⟩
    rw [eliminate he,mul_add,mul_sum,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [mul_left_comm,h j,Int.cast_mul,Int.cast_natCast]
  intro i
  obtain ⟨d,hd⟩ := hw (fun j => if j = i then 1 else 0)
  have hy : (q:ℝ)*x i = d := by simpa using hd
  have hp : 0 ≤ (d:ℝ) := hy ▸ mul_nonneg (Nat.cast_nonneg _) (hn i)
  exact ⟨d.toNat,hy.trans (by exact_mod_cast
    (Int.toNat_of_nonneg (show 0 ≤ d by exact_mod_cast hp)).symm)⟩

theorem clear (he : Fixed l o z x) (hp : ∀ j, 0 < x j)
    {A : U → C → ℤ} {r : U → ℤ} (ha : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hx : Feas A r x)
    (hsp : Submodule.span ℝ (Set.range fun (i : U ⊕ B) (j : C) =>
      (rows l o A i j : ℝ)) = ⊤) :
    Fintype.card C ≤ (used o z).card + Fintype.card U ∧
      ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card U) ∧ Clears q x := by
  let r' i := r i - debit l o z (A i)
  let y (j : Rest l o) := x j.val
  let D (i : U) := diff l o (A i)
  have hy : Feas D r' y := by
    refine ⟨fun _ => hx.1 _,fun i => ?_⟩
    rw [show r' i = r i - debit l o z (A i) from rfl,Int.cast_sub,eq_sub_iff_add_eq]
    exact (eliminate he (A i)).symm.trans (hx.2 i)
  obtain ⟨hs,q,hq,hb,hc⟩ := clear_of_span (fun i => ternary l o (A i) (ha i))
    (span l o A hsp) hy
  have hys : supp y = univ := by ext j; simp [supp,y,(hp _).ne']
  rw [hys,card_univ] at hs
  exact ⟨(overhead he hp).trans (Nat.add_le_add_left hs _),q,hq,hb,restore he hx.1 hc⟩

end
end FracDenom.Blocks
