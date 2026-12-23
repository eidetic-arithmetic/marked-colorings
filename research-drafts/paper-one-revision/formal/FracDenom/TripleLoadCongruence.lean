/-
Degree congruences for the largest supports and the cost of omitting one.
-/
import FracDenom.TripleLoadSize

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


def High (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) :=
  ∀ i ∈ M, Top W (F i)

theorem level_eq (a : 7 ≤ n) (h : Level n m) : ∃ q : ℕ, m = 3 + (n-4)*q := by
  rcases h with k|k|k|k
  · exact ⟨0,by omega⟩
  · exact ⟨1,by omega⟩
  · exact ⟨2,by omega⟩
  exact ⟨3,by omega⟩

theorem High.multiple (p : High W M F) (a : 7 ≤ W.card) (k : z ∈ W) :
    ∃ q : ℕ, deg M F z = M.card*3+(W.card-4)*q := by
  choose! f g using fun i h => level_eq a ((p i h).level _ k)
  refine ⟨∑ i ∈ M, f i,?_⟩
  unfold deg
  rw [sum_congr rfl g,sum_add_distrib,sum_const,smul_eq_mul,mul_sum]

theorem High.sum (p : High W M F) :
    (∑ i ∈ M, (F i).card) = M.card*(3*W.card-8) := by
  rw [sum_congr rfl fun i h => (p i h).total,sum_const,smul_eq_mul]

theorem High.excess (k : High W M F) (p : Load W M F d) :
    W.card.choose 3 + (W.card-1).choose 2*(∑ x ∈ W, d x) + slack W M F d =
      M.card*(3*W.card-8) := by rw [← p.total,k.sum]

theorem deg_erase (F : I → Finset (Finset V)) (z : V) (l : i ∈ M) :
    deg M F z = freq (F i) z + deg (M.erase i) F z := (add_sum_erase _ _ l).symm

theorem High.one (p : High W (M.erase i) F) (a : 7 ≤ W.card)
    (l : i ∈ M) (k : z ∈ W) :
    ∃ q : ℕ, deg M F z = freq (F i) z + (M.card-1)*3+(W.card-4)*q := by
  obtain ⟨q,w⟩ := p.multiple a k
  exact ⟨q,by rw [deg_erase F z l,w,card_erase_of_mem l,add_assoc]⟩

theorem High.two (p : High W ((M.erase i).erase j) F) (a : 7 ≤ W.card)
    (l : i ∈ M) (t : j ∈ M.erase i) (k : z ∈ W) :
    ∃ q : ℕ, deg M F z = freq (F i) z+freq (F j) z+(M.card-2)*3+(W.card-4)*q := by
  obtain ⟨q,w⟩ := p.one a t k
  exact ⟨q,by rw [deg_erase F z l,w,card_erase_of_mem l,Nat.sub_sub]; simp only [add_assoc]⟩

theorem Load.below (p : Load W M F d) (l : i ∈ M) (t : j ∈ M.erase i) :
    W.card.choose 3 + (W.card-1).choose 2*(∑ x ∈ W, d x) + slack W M F d ≤
      (F i).card + (F j).card + (M.card-2)*(3*W.card-8) := by
  have r := sum_le_sum (s:=(M.erase i).erase j) fun b h =>
    (p.full b (mem_erase.mp (mem_erase.mp h).2).2).bound p.wide
  rw [sum_const,smul_eq_mul,card_erase_of_mem t,card_erase_of_mem l] at r
  rw [← p.total,← add_sum_erase M _ l,← add_sum_erase _ _ t]
  simpa only [add_assoc,Nat.sub_sub] using Nat.add_le_add_left
    (Nat.add_le_add_left r (F j).card) (F i).card

theorem ordinary (l : S ⊆ W) (k : ∑ x ∈ W, d x < S.card) : ∃ x ∈ S, d x = 0 := by
  by_contra! n
  have h := sum_le_sum (s:=S) (fun x i => Nat.one_le_iff_ne_zero.mpr (n x i))
  rw [sum_const,smul_eq_mul,mul_one] at h
  exact Nat.not_le.mpr k (h.trans (sum_le_sum_of_subset l))

theorem Load.all_top (p : Load W M F d) (k : ∀ i ∈ M, 3*W.card-8 ≤ (F i).card) :
    High W M F := by
  intro i l
  have := p.wide
  have := k i l
  rcases (p.full i l).classify p.wide with w|w|w|w
  · exact w
  · have := w.total; omega
  · have := w.total; omega
  omega

end FracDenom.TripleLoad
